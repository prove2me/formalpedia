-- Prove2me | Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
-- name    : DSubmissionMultiscaleComposite2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:56:10.793827+00:00
-- url     : https://prove2.me/theorems/390f7fee-16b7-53ed-ac0c-f50ec2950ede
-- title:
--   D module Submission.Multiscale.Composite
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2
import Definitions.hex_ba.hex_16.Def_DSubmissionMultiscaleRectangleKernel2
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The free rectangle composite at the address level

Physical addresses are `Address (PackedHalf m a f)`: two halves, each with `f`
columns of `m` query bits and `a` aux bits. A rectangle reads the source and
the destination endpoints through the charts of `EndpointHalves`, then routes
both to a common address: per column and per half, the spectators at the
query positions other than `j`, and one vector `κ ∈ Space Sym` placed on the
query slot `j` and the aux slots by the fixed bijection `symEnc`. The
destination's right-half ambient vector goes to the common left half and its
left-half vector to the common right half. The spectators stay in place.

`pair` is the address-level core of a free rectangle. The sum over
destination endpoint words, of the destination entry times the source entry
at the matched source word, is `2^((a+1)f)` times the crossed bundle. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart
open AdaptiveDFT.PairedWalshProduct (Address left right phase PackedHalf Active Spectator selectPaired)
noncomputable section

variable {S : Shape}

/-! ## Symbol encoding -/

/-- The fixed bijection between symbols and the active slots of a half-column:
`(p₀, 0)` goes to the query slot, `(p, 0)` for `p ≠ p₀` to inside slot `p`, and
`(p, l)` for `l ≠ 0` to out slot `(p, l)`. -/
def symVal (s : S.Sym) : Unit ⊕ Fin S.auxDim :=
  if h : s.2 = 0 then
    (if hp : s.1 = S.p₀ then .inl () else .inr (S.auxIndex (.inr ⟨s.1, hp⟩)))
  else .inr (S.auxIndex (.inl ⟨s.1, ⟨s.2, h⟩⟩))

theorem symVal_injective : Function.Injective (symVal (S := S)) := by
  rintro ⟨p, l⟩ ⟨q, l'⟩ h
  by_cases hl : l = 0 <;> by_cases hl' : l' = 0
  · subst hl hl'
    by_cases hp : p = S.p₀ <;> by_cases hq : q = S.p₀
    · subst hp hq; rfl
    · simp [symVal, hp, hq] at h
    · simp [symVal, hp, hq] at h
    · simp [symVal, hp, hq] at h
      subst h; rfl
  · subst hl
    by_cases hp : p = S.p₀
    · simp [symVal, hp, hl'] at h
    · simp [symVal, hp, hl'] at h
  · subst hl'
    by_cases hq : q = S.p₀
    · simp [symVal, hq, hl] at h
    · simp [symVal, hq, hl] at h
  · simp [symVal, hl, hl'] at h
    obtain ⟨rfl, h2⟩ := h
    simp at h2
    subst h2; rfl

theorem symVal_bijective : Function.Bijective (symVal (S := S)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨symVal_injective, by rw [S.card_sym, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      add_comm]⟩

def symEnc : S.Sym ≃ Unit ⊕ Fin S.auxDim :=
  Equiv.ofBijective symVal symVal_bijective

/-! ## Halves of an address -/

variable {m f : ℕ}

abbrev Addr (S : Shape) (m f : ℕ) := Address (PackedHalf m S.auxDim f)

def halfAt (x : Addr S m f) (c : Fin f) (h : Bool) : Half.Phys m S.auxDim :=
  fun ω => if h then right x (c, ω) else left x (c, ω)

def ofHalves (g : Fin f → Bool → Half.Phys m S.auxDim) : Addr S m f :=
  Sum.elim (fun k => g k.1 false k.2) (fun k => g k.1 true k.2)

/-- Apply one half chart to every left half and another to every right half. -/
def chartMap (EL ER : Half S.Sym S.auxDim) (x : Addr S m f) : Addr S m f :=
  ofHalves fun c h => (if h then ER else EL).chart (halfAt x c h)

/-- The common half word of a spectator vector and an ambient vector. -/
def enc (j : Fin m) (sp : Space {k : Fin m // k ≠ j}) (κ : Space S.Sym) : Half.Phys m S.auxDim
  | .inl k => if hk : k = j then κ (symEnc.symm (.inl ())) else sp ⟨k, hk⟩
  | .inr i => κ (symEnc.symm (.inr i))

/-- The ambient vector stored in a common half word. -/
def dec (j : Fin m) (ζ : Half.Phys m S.auxDim) : Space S.Sym := fun s =>
  match symEnc s with
  | .inl _ => ζ (.inl j)
  | .inr i => ζ (.inr i)

/-- The ambient vector a route stores: frequencies on the transformed symbols and
the representative on the others. -/
def kap (E : Half S.Sym S.auxDim) (j : Fin m) (ζ : Half.Phys m S.auxDim) : Space S.Sym :=
  fun s => if E.inT s then E.freq ζ s else E.rep j ζ s

/-- The route of one endpoint half. -/
def route (E : Half S.Sym S.auxDim) (j : Fin m) (ζ : Half.Phys m S.auxDim) : Half.Phys m S.auxDim :=
  enc j (Half.spect j ζ) (kap E j ζ)

/-- Source route: halves in place. -/
def routeS (EL ER : Half S.Sym S.auxDim) (j : Fin m) (z : Addr S m f) : Addr S m f :=
  ofHalves fun c h => route (if h then ER else EL) j (halfAt z c h)

/-- Destination route: the ambient vector of the right half goes to the common
left half and vice versa, while the spectators stay in place. -/
def routeD (EL ER : Half S.Sym S.auxDim) (j : Fin m) (z : Addr S m f) : Addr S m f :=
  ofHalves fun c h => enc j (Half.spect j (halfAt z c h))
    (kap (if h then EL else ER) j (halfAt z c (!h)))

/-- Route sign, including the query chirp `z_l(j) z_r(j)` of every column. -/
def routeSign (EL ER : Half S.Sym S.auxDim) (j : Fin m) (z : Addr S m f) : F :=
  ∑ c, (EL.σ j (halfAt z c false) + ER.σ j (halfAt z c true) +
    left z (c, .inl j) * right z (c, .inl j))

/-- The aux part of the chirp: label independent. -/
def auxChirp (x : Addr S m f) : F := ∑ c, ∑ i, left x (c, .inr i) * right x (c, .inr i)

/-- The picked coordinates of an address: the picked aux axes of every half. -/
def pickAt (pick : Fin S.auxDim → Prop) : PackedHalf m S.auxDim f ⊕ PackedHalf m S.auxDim f → Prop
  | .inl (_, .inr i) => pick i
  | .inr (_, .inr i) => pick i
  | _ => False

open Classical in
/-- Address-level partial Walsh entry along the same picked aux axes in every half. -/
def addrEntry (pick : Fin S.auxDim → Prop) (y x : Addr S m f) : ℂ :=
  if ∀ k, ¬ pickAt pick k → x k = y k then
    sign (∑ k, if pickAt pick k then y k * x k else 0) else 0

/-! ## Common addresses -/

/-- The common address read as frequency/rest pairs for a rectangle chart. -/
def commonK (C : RectangleKernel.RChart S.Sym) (j : Fin m) (c : Addr S m f) :
    AdaptiveDFT.FreeFrameKernel.Common (Fin f × RectangleKernel.HS C) (Fin f × RectangleKernel.KS C) :=
  ((fun k => dec j (halfAt c k.1 false) k.2.1, fun k => dec j (halfAt c k.1 false) k.2.1),
   (fun k => dec j (halfAt c k.1 true) k.2.1, fun k => dec j (halfAt c k.1 true) k.2.1))

/-- The spectators of a common address. -/
def commonSp (j : Fin m) (c : Addr S m f) : Address (Spectator j f) :=
  Sum.elim (fun k => left c (k.1, .inl k.2.1)) (fun k => right c (k.1, .inl k.2.1))

/-! ## Basic facts on halves, encodings and common addresses -/

theorem halfAt_ofHalves (g : Fin f → Bool → Half.Phys m S.auxDim) (c : Fin f) (h : Bool) :
    halfAt (ofHalves (S := S) g) c h = g c h := by
  funext ω; cases h <;> rfl

theorem ofHalves_halfAt (x : Addr S m f) : ofHalves (fun c h => halfAt x c h) = x := by
  funext k; rcases k with ⟨c, ω⟩ | ⟨c, ω⟩ <;> rfl

theorem addr_ext {x y : Addr S m f} (h : ∀ c b, halfAt x c b = halfAt y c b) : x = y := by
  rw [← ofHalves_halfAt x, ← ofHalves_halfAt y]
  simp only [h]

theorem dec_enc (j : Fin m) (sp : Space {k : Fin m // k ≠ j}) (κ : Space S.Sym) :
    dec j (enc j sp κ) = κ := by
  funext s
  unfold dec
  rcases hs : symEnc s with u | i
  · have : s = symEnc.symm (.inl ()) := by rw [← hs]; simp
    simp [enc, this]
  · have : s = symEnc.symm (.inr i) := by rw [← hs]; simp
    simp [enc, this]

theorem spect_enc (j : Fin m) (sp : Space {k : Fin m // k ≠ j}) (κ : Space S.Sym) :
    Half.spect j (enc j sp κ) = sp := by
  funext k
  simp [Half.spect, enc, k.2]

theorem enc_dec (j : Fin m) (ζ : Half.Phys m S.auxDim) :
    enc j (Half.spect j ζ) (dec j ζ) = ζ := by
  funext ω
  rcases ω with k | i
  · by_cases hk : k = j
    · subst hk; simp [enc, dec]
    · simp [enc, hk, Half.spect]
  · simp [enc, dec]

theorem enc_inj (j : Fin m) {sp sp' : Space {k : Fin m // k ≠ j}} {κ κ' : Space S.Sym}
    (h : enc j sp κ = enc j sp' κ') : sp = sp' ∧ κ = κ' := by
  constructor
  · rw [← spect_enc j sp κ, h, spect_enc]
  · rw [← dec_enc j sp κ, h, dec_enc]

/-- The common address with given frequency/rest data and spectators. -/
def commonInv (C : RectangleKernel.RChart S.Sym) (j : Fin m)
    (p : AdaptiveDFT.FreeFrameKernel.Common (Fin f × RectangleKernel.HS C) (Fin f × RectangleKernel.KS C) ×
      Address (Spectator j f)) : Addr S m f :=
  ofHalves fun c h =>
    if h then
      enc j (fun k => p.2 (.inr (c, k)))
        (fun s => if hs : C.inH s then p.1.2.1 (c, ⟨s, hs⟩) else p.1.2.2 (c, ⟨s, hs⟩))
    else
      enc j (fun k => p.2 (.inl (c, k)))
        (fun s => if hs : C.inH s then p.1.1.1 (c, ⟨s, hs⟩) else p.1.1.2 (c, ⟨s, hs⟩))

theorem common_bijective (C : RectangleKernel.RChart S.Sym) (j : Fin m) :
    Function.Bijective (fun c : Addr S m f => (commonK C j c, commonSp j c)) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨commonInv C j, fun x => ?_, fun p => ?_⟩
  · apply addr_ext
    intro c b
    rw [commonInv, halfAt_ofHalves]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, commonK, commonSp]
      conv_rhs => rw [← enc_dec j (halfAt x c false)]
      congr 1
      funext s; split_ifs <;> rfl
    · simp only [↓reduceIte, commonK, commonSp]
      conv_rhs => rw [← enc_dec j (halfAt x c true)]
      congr 1
      funext s; split_ifs <;> rfl
  · obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, sp⟩ := p
    simp only [commonK, commonSp, commonInv, halfAt_ofHalves, Bool.false_eq_true, ↓reduceIte,
      dec_enc]
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) ?_
    · funext k; simp [k.2.2]
    · funext k; simp [k.2.2]
    · funext k; simp [k.2.2]
    · funext k; simp [k.2.2]
    · funext k
      rcases k with ⟨c, k⟩ | ⟨c, k⟩ <;> simp [left, right, ofHalves, enc, k.2]

/-! ## Walsh entries as products -/

/-- One coordinate of a partial Walsh entry. -/
def wf (P : Prop) [Decidable P] (u v : F) : ℂ := if P then sign (u * v) else if v = u then 1 else 0

theorem wf_congr {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q) (u v : F) :
    wf P u v = wf Q u v := by
  by_cases hp : P
  · simp [wf, hp, h.mp hp]
  · simp [wf, hp, mt h.mpr hp]

theorem wf_symm (P : Prop) [Decidable P] (u v : F) : wf P u v = wf P v u := by
  by_cases hp : P
  · simp [wf, hp, mul_comm]
  · simp [wf, hp, eq_comm]

theorem walsh_prod {ι : Type} [Fintype ι] (P : ι → Prop) (dP : DecidablePred P) (b a : Space ι)
    (dC : Decidable (∀ k, ¬ P k → a k = b k)) :
    (if ∀ k, ¬ P k → a k = b k then sign (∑ k, if P k then b k * a k else 0) else 0) =
      ∏ k, wf (P k) (b k) (a k) := by
  split_ifs with h
  · rw [sign_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : P k
    · simp [wf, hk]
    · simp [wf, hk, h k hk, sign]
  · push Not at h
    obtain ⟨k, hk, hne⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [wf, hk, hne])

theorem halfEntry_prod (E : Half S.Sym S.auxDim) (ζ η : Half.Phys m S.auxDim) :
    E.halfEntry ζ η = ∏ ω, wf (E.pickω ω) (ζ ω) (η ω) := by
  unfold Half.halfEntry; exact walsh_prod _ _ ζ η _

open Classical in
theorem addrEntry_prod (pick : Fin S.auxDim → Prop) (y x : Addr S m f) :
    addrEntry pick y x = ∏ k, wf (pickAt pick k) (y k) (x k) := by
  unfold addrEntry; exact walsh_prod _ _ y x _

open Classical in
theorem addrEntry_symm (pick : Fin S.auxDim → Prop) (y x : Addr S m f) :
    addrEntry pick y x = addrEntry pick x y := by
  rw [addrEntry_prod, addrEntry_prod]
  exact Finset.prod_congr rfl fun k _ => wf_symm _ _ _

open Classical in
theorem addrEntry_halves (pick : Fin S.auxDim → Prop) (EL ER : Half S.Sym S.auxDim)
    (hL : ∀ i, EL.pick i ↔ pick i) (hR : ∀ i, ER.pick i ↔ pick i) (z w : Addr S m f) :
    addrEntry pick z w = ∏ c, (EL.halfEntry (halfAt z c false) (halfAt w c false) *
      ER.halfEntry (halfAt z c true) (halfAt w c true)) := by
  rw [addrEntry_prod, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [halfEntry_prod, halfEntry_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    rcases ω with k | i
    · exact wf_congr Iff.rfl _ _
    · exact wf_congr (hL i).symm _ _
  · refine Finset.prod_congr rfl fun ω _ => ?_
    rcases ω with k | i
    · exact wf_congr Iff.rfl _ _
    · exact wf_congr (hR i).symm _ _

/-- The condition of a target entry. -/
def tcond (E : Half S.Sym S.auxDim) (j : Fin m) (ζ ξ : Half.Phys m S.auxDim) : Prop :=
  Half.spect j ζ = Half.spect j ξ ∧ ∀ s, ¬ E.inT s → E.rep j ζ s = E.Θ (Half.act j ξ) s

/-- The exponent of a target entry. -/
def texp (E : Half S.Sym S.auxDim) (j : Fin m) (ζ ξ : Half.Phys m S.auxDim) : F :=
  ∑ s, if E.inT s then E.freq ζ s * E.Θ (Half.act j ξ) s else 0

open Classical in
theorem target_eq (E : Half S.Sym S.auxDim) (j : Fin m) (ζ ξ : Half.Phys m S.auxDim) :
    E.target j ζ ξ = if tcond E j ζ ξ then sign (texp E j ζ ξ) else 0 := by
  by_cases h : tcond E j ζ ξ
  · rw [if_pos h]; unfold Half.target; exact if_pos h
  · rw [if_neg h]; unfold Half.target; exact if_neg h

theorem lhs_eq (pick : Fin S.auxDim → Prop) (EL ER : Half S.Sym S.auxDim)
    (hL : ∀ i, EL.pick i ↔ pick i) (hR : ∀ i, ER.pick i ↔ pick i) (j : Fin m) (z x : Addr S m f) :
    addrEntry pick z (chartMap EL ER x) * sign (routeSign EL ER j z) =
      ∏ c, (EL.target j (halfAt z c false) (halfAt x c false) *
        ER.target j (halfAt z c true) (halfAt x c true) *
        sign (left z (c, .inl j) * right z (c, .inl j))) := by
  rw [addrEntry_halves pick EL ER hL hR, routeSign, sign_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [chartMap, halfAt_ofHalves, Bool.false_eq_true, ↓reduceIte]
  rw [sign_add, sign_add, ← EL.half_entry j, ← ER.half_entry j]
  ring

open Classical in
theorem prod_target (EL ER : Half S.Sym S.auxDim) (j : Fin m) (z x : Addr S m f) :
    ∏ c, (EL.target j (halfAt z c false) (halfAt x c false) *
        ER.target j (halfAt z c true) (halfAt x c true) *
        sign (left z (c, .inl j) * right z (c, .inl j))) =
      if ∀ c, tcond EL j (halfAt z c false) (halfAt x c false) ∧
          tcond ER j (halfAt z c true) (halfAt x c true) then
        sign (∑ c, (texp EL j (halfAt z c false) (halfAt x c false) +
          texp ER j (halfAt z c true) (halfAt x c true)) +
          ∑ c, left x (c, .inl j) * right x (c, .inl j))
      else 0 := by
  by_cases hall : ∀ c, tcond EL j (halfAt z c false) (halfAt x c false) ∧
      tcond ER j (halfAt z c true) (halfAt x c true)
  · rw [if_pos hall, sign_add, sign_sum, sign_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [target_eq, target_eq, if_pos (hall c).1, if_pos (hall c).2, sign_add]
    have hl : left z (c, .inl j) = left x (c, .inl j) :=
      EL.cond_query j (halfAt z c false) (halfAt x c false) (hall c).1.1 (hall c).1.2
    have hr : right z (c, .inl j) = right x (c, .inl j) :=
      ER.cond_query j (halfAt z c true) (halfAt x c true) (hall c).2.1 (hall c).2.2
    rw [hl, hr]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨c, hc⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    by_cases h1 : tcond EL j (halfAt z c false) (halfAt x c false)
    · rw [target_eq ER, if_neg (hc h1)]; ring
    · rw [target_eq EL, if_neg h1]; ring

/-! ## Selection and routes -/

theorem phase_sel (j : Fin m) (x : Addr S m f) :
    phase (selectPaired j x).1 = ∑ c, left x (c, .inl j) * right x (c, .inl j) + auxChirp x :=
  (AdaptiveDFT.PairedWalshProduct.test_active j x).symm

theorem sel_snd (j : Fin m) (x : Addr S m f) : (selectPaired j x).2 = commonSp j x := by
  funext k; rcases k with ⟨c, k⟩ | ⟨c, k⟩ <;> rfl

theorem column_left (j : Fin m) (x : Addr S m f) (c : Fin f) :
    FrameKernel.Frames.column (left (selectPaired j x).1) c = Half.act j (halfAt x c false) := by
  funext u; rcases u with u | i <;> rfl

theorem column_right (j : Fin m) (x : Addr S m f) (c : Fin f) :
    FrameKernel.Frames.column (right (selectPaired j x).1) c = Half.act j (halfAt x c true) := by
  funext u; rcases u with u | i <;> rfl

theorem commonSp_enc (j : Fin m) (z : Addr S m f) (κ : Fin f → Bool → Space S.Sym) :
    commonSp j (ofHalves (S := S) fun c h => enc j (Half.spect j (halfAt z c h)) (κ c h)) =
      commonSp j z := by
  funext k; rcases k with ⟨c, k⟩ | ⟨c, k⟩ <;> simp [commonSp, left, right, ofHalves, enc, k.2, Half.spect, halfAt]

theorem commonSp_eq_iff (j : Fin m) (z x : Addr S m f) :
    commonSp j z = commonSp j x ↔ ∀ c, Half.spect j (halfAt z c false) = Half.spect j (halfAt x c false) ∧
      Half.spect j (halfAt z c true) = Half.spect j (halfAt x c true) := by
  constructor
  · intro h c
    exact ⟨funext fun k => congrFun h (.inl (c, k)), funext fun k => congrFun h (.inr (c, k))⟩
  · intro h
    funext k; rcases k with ⟨c, k⟩ | ⟨c, k⟩
    · exact congrFun (h c).1 k
    · exact congrFun (h c).2 k

theorem commonK_routeS (C : RectangleKernel.RChart S.Sym) (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (z : Addr S m f) :
    commonK C j (routeS EL ER j z) =
      ((fun k => kap EL j (halfAt z k.1 false) k.2.1, fun k => kap EL j (halfAt z k.1 false) k.2.1),
       (fun k => kap ER j (halfAt z k.1 true) k.2.1, fun k => kap ER j (halfAt z k.1 true) k.2.1)) := by
  simp [commonK, routeS, halfAt_ofHalves, route, dec_enc]

theorem commonK_routeD (C : RectangleKernel.RChart S.Sym) (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (z : Addr S m f) :
    commonK C j (routeD EL ER j z) =
      ((fun k => kap ER j (halfAt z k.1 true) k.2.1, fun k => kap ER j (halfAt z k.1 true) k.2.1),
       (fun k => kap EL j (halfAt z k.1 false) k.2.1, fun k => kap EL j (halfAt z k.1 false) k.2.1)) := by
  simp [commonK, routeD, halfAt_ofHalves, dec_enc]

theorem sum_sub {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (g : α → F) :
    ∑ s : {s // P s}, g s = ∑ s, if P s then g s else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) g).symm

/-! ## Slices of the crossed factorization -/

section Slices
open RectangleKernel (HS KS srcSlice dstSlice)
open FrameKernel.Frames (column halfImage)

variable (C : RectangleKernel.RChart S.Sym) (E : Half S.Sym S.auxDim)
  (M : Space (Unit ⊕ Fin S.auxDim) →ₗ[F] Space S.Sym) (j : Fin m)
  (ζ ξ : Fin f → Half.Phys m S.auxDim) (W : Space (Active S.auxDim f))
  (hW : ∀ c, column W c = Half.act j (ξ c))

include hW in
theorem src_rest_iff (hΘ : ∀ ξ, E.Θ ξ = C.src (M ξ)) (hT : ∀ s, E.inT s ↔ C.inH s) :
    ((fun k : Fin f × KS C => kap E j (ζ k.1) k.2.1) = (srcSlice C (halfImage M W)).rest) ↔
      ∀ c s, ¬ E.inT s → E.rep j (ζ c) s = E.Θ (Half.act j (ξ c)) s := by
  have hr : ∀ k : Fin f × KS C, (srcSlice C (halfImage M W)).rest k =
      E.Θ (Half.act j (ξ k.1)) k.2.1 := by
    intro k
    show C.src (M (column W k.1)) k.2.1 = _
    rw [hW, hΘ]
  have hk : ∀ k : Fin f × KS C, kap E j (ζ k.1) k.2.1 = E.rep j (ζ k.1) k.2.1 := fun k => by
    simp [kap, (hT _).not.mpr k.2.2]
  rw [funext_iff]
  simp only [hr, hk]
  constructor
  · intro h c s hs; exact h (c, ⟨s, (hT s).not.mp hs⟩)
  · intro h k; exact h k.1 k.2.1 ((hT _).not.mpr k.2.2)

include hW in
theorem src_exp (hΘ : ∀ ξ, E.Θ ξ = C.src (M ξ)) (hT : ∀ s, E.inT s ↔ C.inH s) :
    (srcSlice C (halfImage M W)).exponent (fun k : Fin f × HS C => kap E j (ζ k.1) k.2.1) =
      ∑ c, texp E j (ζ c) (ξ c) := by
  have hi : ∀ k : Fin f × HS C, (srcSlice C (halfImage M W)).input k =
      E.Θ (Half.act j (ξ k.1)) k.2.1 := by
    intro k
    show C.src (M (column W k.1)) k.2.1 = _
    rw [hW, hΘ]
  have hs : dot (fun k : Fin f × HS C => kap E j (ζ k.1) k.2.1) (srcSlice C (halfImage M W)).shift = 0 := by
    simp [srcSlice, dot]
  unfold AdaptiveDFT.FreeFrameKernel.Slice.exponent
  rw [hs, add_zero]
  unfold dot
  simp only [hi]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show (∑ s : HS C, kap E j (ζ c) s.1 * E.Θ (Half.act j (ξ c)) s.1) =
    ∑ s, if C.inH s then kap E j (ζ c) s * E.Θ (Half.act j (ξ c)) s else 0 from sum_sub C.inH (fun s => kap E j (ζ c) s * E.Θ (Half.act j (ξ c)) s)]
  unfold texp
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : C.inH s
  · have h' := (hT s).mpr h
    simp [h, h', kap]
  · have h' := (hT s).not.mpr h
    simp [h, h']

include hW in
theorem dst_rest_iff (hΘ : ∀ ξ, E.Θ ξ = C.dst (M ξ)) (hT : ∀ s, E.inT s ↔ ¬ C.inH s) :
    ((fun k : Fin f × HS C => kap E j (ζ k.1) k.2.1) = (dstSlice C (halfImage M W)).rest) ↔
      ∀ c s, ¬ E.inT s → E.rep j (ζ c) s = E.Θ (Half.act j (ξ c)) s := by
  have hr : ∀ k : Fin f × HS C, (dstSlice C (halfImage M W)).rest k =
      E.Θ (Half.act j (ξ k.1)) k.2.1 := by
    intro k
    show C.dst (M (column W k.1)) k.2.1 = _
    rw [hW, hΘ]
  have hk : ∀ k : Fin f × HS C, kap E j (ζ k.1) k.2.1 = E.rep j (ζ k.1) k.2.1 := fun k => by
    have : ¬ E.inT k.2.1 := fun h => (hT _).mp h k.2.2
    simp [kap, this]
  rw [funext_iff]
  simp only [hr, hk]
  constructor
  · intro h c s hs
    exact h (c, ⟨s, not_not.mp ((hT s).not.mp hs)⟩)
  · intro h k; exact h k.1 k.2.1 (fun h' => (hT _).mp h' k.2.2)

include hW in
theorem dst_exp (hΘ : ∀ ξ, E.Θ ξ = C.dst (M ξ)) (hT : ∀ s, E.inT s ↔ ¬ C.inH s) :
    (dstSlice C (halfImage M W)).exponent (fun k : Fin f × KS C => kap E j (ζ k.1) k.2.1) =
      ∑ c, texp E j (ζ c) (ξ c) := by
  have hi : ∀ k : Fin f × KS C, (dstSlice C (halfImage M W)).input k =
      E.Θ (Half.act j (ξ k.1)) k.2.1 := by
    intro k
    show C.dst (M (column W k.1)) k.2.1 = _
    rw [hW, hΘ]
  have hs : dot (fun k : Fin f × KS C => kap E j (ζ k.1) k.2.1) (dstSlice C (halfImage M W)).shift = 0 := by
    simp [dstSlice, dot]
  unfold AdaptiveDFT.FreeFrameKernel.Slice.exponent
  rw [hs, add_zero]
  unfold dot
  simp only [hi]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show (∑ s : KS C, kap E j (ζ c) s.1 * E.Θ (Half.act j (ξ c)) s.1) =
    ∑ s, if ¬ C.inH s then kap E j (ζ c) s * E.Θ (Half.act j (ξ c)) s else 0 from sum_sub (fun s => ¬ C.inH s) (fun s => kap E j (ζ c) s * E.Θ (Half.act j (ξ c)) s)]
  unfold texp
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : C.inH s
  · have h' : ¬ E.inT s := fun h' => (hT s).mp h' h
    simp [h, h']
  · have h' := (hT s).mpr h
    simp [h, h', kap]

end Slices

/-! ## The rectangle -/

variable (hL : Odd S.L) (R : S.Rect) (ps : Fin S.L) (hps : ps ≠ R.pt) (O : S.Order ps)
  (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) (O' : S.Order R.pt)
  (hO' : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O'.pos k ∉ R.D)

/-- The rectangle chart. -/
def Rect.chart : RectangleKernel.RChart S.Sym :=
  RectangleKernel.RChart.pivot R.I R.t (by simp [Rect.I, Rect.t, R.hpt]) R.inH

omit hL R ps hps O hO O' hO' in
theorem kap_inj (E : Half S.Sym S.auxDim) (j : Fin m) {ζ ζ' : Half.Phys m S.auxDim}
    (hs : Half.spect j ζ = Half.spect j ζ') (hk : kap E j ζ = kap E j ζ') : ζ = ζ' := by
  refine E.data_inj j ζ ζ' hs (fun s h => ?_) (fun s h => ?_)
  · have := congrFun hk s; simpa [kap, h] using this
  · have := congrFun hk s; simpa [kap, h] using this

omit hL R ps hps O hO O' hO' in
theorem routeS_injective (EL ER : Half S.Sym S.auxDim) (j : Fin m) :
    Function.Injective (routeS (f := f) EL ER j) := by
  intro z z' h
  apply addr_ext
  intro c b
  have h1 := congrArg (fun x => halfAt x c b) h
  simp only [routeS, halfAt_ofHalves, route] at h1
  obtain ⟨hs, hk⟩ := enc_inj j h1
  exact kap_inj _ j hs hk

omit hL R ps hps O hO O' hO' in
theorem routeD_injective (EL ER : Half S.Sym S.auxDim) (j : Fin m) :
    Function.Injective (routeD (f := f) EL ER j) := by
  intro z z' h
  apply addr_ext
  intro c b
  have h1 := congrArg (fun x => halfAt x c b) h
  have h2 := congrArg (fun x => halfAt x c (!b)) h
  simp only [routeD, halfAt_ofHalves, Bool.not_not] at h1 h2
  exact kap_inj _ j (enc_inj j h1).1 (enc_inj j h2).2

theorem routeS_bijective (j : Fin m) :
    Function.Bijective (routeS (f := f) (R.srcHalf hL false ps hps O hO) (R.srcHalf hL true ps hps O hO) j) :=
  ⟨routeS_injective _ _ j, Finite.injective_iff_surjective.mp (routeS_injective _ _ j)⟩

theorem routeD_bijective (j : Fin m) :
    Function.Bijective (routeD (f := f) (R.dstHalf hL false O' hO') (R.dstHalf hL true O' hO') j) :=
  ⟨routeD_injective _ _ j, Finite.injective_iff_surjective.mp (routeD_injective _ _ j)⟩

/-! ## The four slices of the rectangle -/

theorem srcL_rest (j : Fin m) (z x : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.KS R.chart =>
        kap (R.srcHalf hL false ps hps O hO) j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.rest) ↔
    ∀ c s, ¬ (R.srcHalf hL false ps hps O hO).inT s →
      (R.srcHalf hL false ps hps O hO).rep j (halfAt z c false) s =
        (R.srcHalf hL false ps hps O hO).Θ (Half.act j (halfAt x c false)) s :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL false ps hps O hO).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).primal R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL false ps hps O hO).inT s ↔ R.chart.inH s := R.src_inT hL false ps hps O hO
  have := src_rest_iff (C := R.chart) (E := R.srcHalf hL false ps hps O hO)
    (M := (S.frames hL S.auxIndex).primal R.v) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt x c false) (W := left (selectPaired j x).1) (column_left j x) hΘ hT
  exact this

theorem srcR_rest (j : Fin m) (z x : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.KS R.chart =>
        kap (R.srcHalf hL true ps hps O hO) j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.rest) ↔
    ∀ c s, ¬ (R.srcHalf hL true ps hps O hO).inT s →
      (R.srcHalf hL true ps hps O hO).rep j (halfAt z c true) s =
        (R.srcHalf hL true ps hps O hO).Θ (Half.act j (halfAt x c true)) s :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL true ps hps O hO).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).dual R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL true ps hps O hO).inT s ↔ R.chart.inH s := R.src_inT hL true ps hps O hO
  have := src_rest_iff (C := R.chart) (E := R.srcHalf hL true ps hps O hO)
    (M := (S.frames hL S.auxIndex).dual R.v) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt x c true) (W := right (selectPaired j x).1) (column_right j x) hΘ hT
  exact this

theorem srcL_exp (j : Fin m) (z x : Addr S m f) :
    (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.exponent
        (fun k : Fin f × RectangleKernel.HS R.chart =>
          kap (R.srcHalf hL false ps hps O hO) j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp (R.srcHalf hL false ps hps O hO) j (halfAt z c false) (halfAt x c false) :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL false ps hps O hO).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).primal R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL false ps hps O hO).inT s ↔ R.chart.inH s := R.src_inT hL false ps hps O hO
  have := src_exp (C := R.chart) (E := R.srcHalf hL false ps hps O hO)
    (M := (S.frames hL S.auxIndex).primal R.v) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt x c false) (W := left (selectPaired j x).1) (column_left j x) hΘ hT
  exact this

theorem srcR_exp (j : Fin m) (z x : Addr S m f) :
    (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.exponent
        (fun k : Fin f × RectangleKernel.HS R.chart =>
          kap (R.srcHalf hL true ps hps O hO) j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp (R.srcHalf hL true ps hps O hO) j (halfAt z c true) (halfAt x c true) :=
  by
  have hΘ : ∀ ξ, (R.srcHalf hL true ps hps O hO).Θ ξ = R.chart.src ((S.frames hL S.auxIndex).dual R.v ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.srcHalf hL true ps hps O hO).inT s ↔ R.chart.inH s := R.src_inT hL true ps hps O hO
  have := src_exp (C := R.chart) (E := R.srcHalf hL true ps hps O hO)
    (M := (S.frames hL S.auxIndex).dual R.v) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt x c true) (W := right (selectPaired j x).1) (column_right j x) hΘ hT
  exact this

theorem dstL_rest (j : Fin m) (z y : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.HS R.chart =>
        kap (R.dstHalf hL false O' hO') j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.rest) ↔
    ∀ c s, ¬ (R.dstHalf hL false O' hO').inT s →
      (R.dstHalf hL false O' hO').rep j (halfAt z c false) s =
        (R.dstHalf hL false O' hO').Θ (Half.act j (halfAt y c false)) s :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL false O' hO').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).primal R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL false O' hO').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL false O' hO'
  have := dst_rest_iff (C := R.chart) (E := R.dstHalf hL false O' hO')
    (M := (S.frames hL S.auxIndex).primal R.w) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt y c false) (W := left (selectPaired j y).1) (column_left j y) hΘ hT
  exact this

theorem dstR_rest (j : Fin m) (z y : Addr S m f) :
    ((fun k : Fin f × RectangleKernel.HS R.chart =>
        kap (R.dstHalf hL true O' hO') j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.rest) ↔
    ∀ c s, ¬ (R.dstHalf hL true O' hO').inT s →
      (R.dstHalf hL true O' hO').rep j (halfAt z c true) s =
        (R.dstHalf hL true O' hO').Θ (Half.act j (halfAt y c true)) s :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL true O' hO').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).dual R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL true O' hO').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL true O' hO'
  have := dst_rest_iff (C := R.chart) (E := R.dstHalf hL true O' hO')
    (M := (S.frames hL S.auxIndex).dual R.w) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt y c true) (W := right (selectPaired j y).1) (column_right j y) hΘ hT
  exact this

theorem dstL_exp (j : Fin m) (z y : Addr S m f) :
    (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.exponent
        (fun k : Fin f × RectangleKernel.KS R.chart =>
          kap (R.dstHalf hL false O' hO') j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp (R.dstHalf hL false O' hO') j (halfAt z c false) (halfAt y c false) :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL false O' hO').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).primal R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL false O' hO').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL false O' hO'
  have := dst_exp (C := R.chart) (E := R.dstHalf hL false O' hO')
    (M := (S.frames hL S.auxIndex).primal R.w) (j := j) (ζ := fun c => halfAt z c false)
    (ξ := fun c => halfAt y c false) (W := left (selectPaired j y).1) (column_left j y) hΘ hT
  exact this

theorem dstR_exp (j : Fin m) (z y : Addr S m f) :
    (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.exponent
        (fun k : Fin f × RectangleKernel.KS R.chart =>
          kap (R.dstHalf hL true O' hO') j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp (R.dstHalf hL true O' hO') j (halfAt z c true) (halfAt y c true) :=
  by
  have hΘ : ∀ ξ, (R.dstHalf hL true O' hO').Θ ξ = R.chart.dst ((S.frames hL S.auxIndex).dual R.w ξ) :=
    fun _ => rfl
  have hT : ∀ s, (R.dstHalf hL true O' hO').inT s ↔ ¬ R.chart.inH s := R.dst_inT hL true O' hO'
  have := dst_exp (C := R.chart) (E := R.dstHalf hL true O' hO')
    (M := (S.frames hL S.auxIndex).dual R.w) (j := j) (ζ := fun c => halfAt z c true)
    (ξ := fun c => halfAt y c true) (W := right (selectPaired j y).1) (column_right j y) hΘ hT
  exact this

/-- The source side: the combined source entry is the chirped source term of the
crossed factorization at the routed common address. -/
theorem src_side (j : Fin m) (z x : Addr S m f) :
    let EL := R.srcHalf hL false ps hps O hO
    let ER := R.srcHalf hL true ps hps O hO
    let c := routeS EL ER j z
    addrEntry R.srcPick z (chartMap EL ER x) * sign (routeSign EL ER j z) * sign (auxChirp x) =
      sign (phase (selectPaired j x).1) *
        (if commonSp j c = (selectPaired j x).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.src
          (RectangleKernel.srcHalves (S.frames hL S.auxIndex) (R.chart) R.v (selectPaired j x).1)
          (commonK R.chart j c) := by
  intro EL ER c
  have hpL : ∀ i, EL.pick i ↔ R.srcPick i := fun _ => Iff.rfl
  have hpR : ∀ i, ER.pick i ↔ R.srcPick i := fun _ => Iff.rfl
  rw [lhs_eq R.srcPick EL ER hpL hpR j z x, prod_target, phase_sel, sel_snd]
  have hsp : commonSp j c = commonSp j z := commonSp_enc j z _
  have hk : commonK R.chart j c = _ := commonK_routeS R.chart EL ER j z
  rw [hsp, hk]
  unfold AdaptiveDFT.FreeFrameKernel.src
  dsimp only
  have e1 : (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.exponent
      (fun k => kap EL j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp EL j (halfAt z c false) (halfAt x c false) := srcL_exp hL R ps hps O hO j z x
  have e2 : (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.exponent
      (fun k => kap ER j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp ER j (halfAt z c true) (halfAt x c true) := srcR_exp hL R ps hps O hO j z x
  have r1 : (fun k : Fin f × RectangleKernel.KS R.chart => kap EL j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).1.rest ↔
      ∀ c s, ¬ EL.inT s → EL.rep j (halfAt z c false) s = EL.Θ (Half.act j (halfAt x c false)) s :=
    srcL_rest hL R ps hps O hO j z x
  have r2 : (fun k : Fin f × RectangleKernel.KS R.chart => kap ER j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.srcHalves (S.frames hL S.auxIndex) R.chart R.v (selectPaired j x).1).2.rest ↔
      ∀ c s, ¬ ER.inT s → ER.rep j (halfAt z c true) s = ER.Θ (Half.act j (halfAt x c true)) s :=
    srcR_rest hL R ps hps O hO j z x
  rw [e1, e2]
  by_cases hall : ∀ c, tcond EL j (halfAt z c false) (halfAt x c false) ∧
      tcond ER j (halfAt z c true) (halfAt x c true)
  · have hs : commonSp j z = commonSp j x :=
      (commonSp_eq_iff j z x).mpr fun c => ⟨(hall c).1.1, (hall c).2.1⟩
    rw [if_pos hall, if_pos hs, if_pos ⟨r1.mpr fun c => (hall c).1.2, r2.mpr fun c => (hall c).2.2⟩]
    simp only [Finset.sum_add_distrib, sign_add]
    ring
  · rw [if_neg hall]
    by_cases hs : commonSp j z = commonSp j x
    · rw [if_pos hs, if_neg]
      · ring
      · rintro ⟨h1, h2⟩
        exact hall fun c => ⟨⟨((commonSp_eq_iff j z x).mp hs c).1, r1.mp h1 c⟩,
          ⟨((commonSp_eq_iff j z x).mp hs c).2, r2.mp h2 c⟩⟩
    · rw [if_neg hs]; ring

/-- The destination side. -/
theorem dst_side (j : Fin m) (y z : Addr S m f) :
    let EL := R.dstHalf hL false O' hO'
    let ER := R.dstHalf hL true O' hO'
    let c := routeD EL ER j z
    addrEntry R.dstPick (chartMap EL ER y) z * sign (routeSign EL ER j z) * sign (auxChirp y) =
      sign (phase (selectPaired j y).1) *
        (if commonSp j c = (selectPaired j y).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.dst
          (RectangleKernel.dstHalves (S.frames hL S.auxIndex) (R.chart) R.w (selectPaired j y).1)
          (commonK R.chart j c) := by
  intro EL ER c
  have hpL : ∀ i, EL.pick i ↔ R.dstPick i := fun _ => Iff.rfl
  have hpR : ∀ i, ER.pick i ↔ R.dstPick i := fun _ => Iff.rfl
  rw [addrEntry_symm, lhs_eq R.dstPick EL ER hpL hpR j z y, prod_target, phase_sel, sel_snd]
  have hsp : commonSp j c = commonSp j z := commonSp_enc j z _
  have hk : commonK R.chart j c = _ := commonK_routeD R.chart EL ER j z
  rw [hsp, hk]
  unfold AdaptiveDFT.FreeFrameKernel.dst
  dsimp only
  have e1 : (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.exponent
      (fun k => kap EL j (halfAt z k.1 false) k.2.1) =
      ∑ c, texp EL j (halfAt z c false) (halfAt y c false) := dstL_exp hL R O' hO' j z y
  have e2 : (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.exponent
      (fun k => kap ER j (halfAt z k.1 true) k.2.1) =
      ∑ c, texp ER j (halfAt z c true) (halfAt y c true) := dstR_exp hL R O' hO' j z y
  have r1 : (fun k : Fin f × RectangleKernel.HS R.chart => kap EL j (halfAt z k.1 false) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).1.rest ↔
      ∀ c s, ¬ EL.inT s → EL.rep j (halfAt z c false) s = EL.Θ (Half.act j (halfAt y c false)) s :=
    dstL_rest hL R O' hO' j z y
  have r2 : (fun k : Fin f × RectangleKernel.HS R.chart => kap ER j (halfAt z k.1 true) k.2.1) =
      (RectangleKernel.dstHalves (S.frames hL S.auxIndex) R.chart R.w (selectPaired j y).1).2.rest ↔
      ∀ c s, ¬ ER.inT s → ER.rep j (halfAt z c true) s = ER.Θ (Half.act j (halfAt y c true)) s :=
    dstR_rest hL R O' hO' j z y
  rw [e1, e2]
  by_cases hall : ∀ c, tcond EL j (halfAt z c false) (halfAt y c false) ∧
      tcond ER j (halfAt z c true) (halfAt y c true)
  · have hs : commonSp j z = commonSp j y :=
      (commonSp_eq_iff j z y).mpr fun c => ⟨(hall c).1.1, (hall c).2.1⟩
    rw [if_pos hall, if_pos hs, if_pos ⟨r2.mpr fun c => (hall c).2.2, r1.mpr fun c => (hall c).1.2⟩]
    simp only [Finset.sum_add_distrib, sign_add]
    ring
  · rw [if_neg hall]
    by_cases hs : commonSp j z = commonSp j y
    · rw [if_pos hs, if_neg]
      · ring
      · rintro ⟨h2, h1⟩
        exact hall fun c => ⟨⟨((commonSp_eq_iff j z y).mp hs c).1, r1.mp h1 c⟩,
          ⟨((commonSp_eq_iff j z y).mp hs c).2, r2.mp h2 c⟩⟩
    · rw [if_neg hs]; ring

set_option synthInstance.maxSize 1024 in
/-- The address-level core of a free rectangle. -/
theorem pair (j : Fin m) (y x : Addr S m f) :
    let SL := R.srcHalf hL false ps hps O hO
    let SR := R.srcHalf hL true ps hps O hO
    let DL := R.dstHalf hL false O' hO'
    let DR := R.dstHalf hL true O' hO'
    let rs := Equiv.ofBijective _ (routeS_bijective (f := f) hL R ps hps O hO j)
    let rd := routeD (f := f) DL DR j
    ∑ z : Addr S m f,
      (addrEntry R.dstPick (chartMap DL DR y) z * sign (routeSign DL DR j z) * sign (auxChirp y)) *
      (addrEntry R.srcPick (rs.symm (rd z)) (chartMap SL SR x) *
        sign (routeSign SL SR j (rs.symm (rd z))) * sign (auxChirp x)) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle R.v R.w j y x := by
  intro SL SR DL DR rs rd
  let Φ := S.frames hL S.auxIndex
  let Yh := RectangleKernel.dstHalves Φ R.chart R.w (selectPaired j y).1
  let Xh := RectangleKernel.srcHalves Φ R.chart R.v (selectPaired j x).1
  let sY := sign (phase (selectPaired j y).1)
  let sX := sign (phase (selectPaired j x).1)
  let G : AdaptiveDFT.FreeFrameKernel.Common (Fin f × RectangleKernel.HS R.chart)
      (Fin f × RectangleKernel.KS R.chart) × Address (Spectator j f) → ℂ := fun p =>
    (sY * (if p.2 = (selectPaired j y).2 then 1 else 0) * AdaptiveDFT.FreeFrameKernel.dst Yh p.1) *
      (sX * (if p.2 = (selectPaired j x).2 then 1 else 0) * AdaptiveDFT.FreeFrameKernel.src Xh p.1)
  have hd : ∀ z, addrEntry R.dstPick (chartMap DL DR y) z * sign (routeSign DL DR j z) *
      sign (auxChirp y) = sY * (if commonSp j (rd z) = (selectPaired j y).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.dst Yh (commonK R.chart j (rd z)) :=
    fun z => dst_side hL R O' hO' j y z
  have hs : ∀ z, addrEntry R.srcPick z (chartMap SL SR x) * sign (routeSign SL SR j z) *
      sign (auxChirp x) = sX * (if commonSp j (routeS SL SR j z) = (selectPaired j x).2 then 1 else 0) *
        AdaptiveDFT.FreeFrameKernel.src Xh (commonK R.chart j (routeS SL SR j z)) :=
    fun z => src_side hL R ps hps O hO j z x
  have hrs : ∀ c, routeS SL SR j (rs.symm c) = c := fun c => rs.apply_symm_apply c
  have h1 : ∀ z, (addrEntry R.dstPick (chartMap DL DR y) z * sign (routeSign DL DR j z) *
      sign (auxChirp y)) * (addrEntry R.srcPick (rs.symm (rd z)) (chartMap SL SR x) *
        sign (routeSign SL SR j (rs.symm (rd z))) * sign (auxChirp x)) =
      G (commonK R.chart j (rd z), commonSp j (rd z)) := by
    intro z
    rw [hd z, hs (rs.symm (rd z)), hrs]
  rw [Finset.sum_congr rfl fun z _ => h1 z]
  rw [show (∑ z, G (commonK R.chart j (rd z), commonSp j (rd z))) =
      ∑ c, G (commonK R.chart j c, commonSp j c) from
    (Equiv.ofBijective rd (routeD_bijective hL R O' hO' j)).sum_comp
      (fun c => G (commonK R.chart j c, commonSp j c))]
  rw [show (∑ c, G (commonK R.chart j c, commonSp j c)) = ∑ p, G p from
    (Equiv.ofBijective _ (common_bijective (f := f) R.chart j)).sum_comp G]
  rw [Fintype.sum_prod_type, RectangleKernel.bundle_factor Φ R.chart]
  have hsp : ∀ k, ∑ sp : Address (Spectator j f), G (k, sp) =
      sY * sX * (if (selectPaired j y).2 = (selectPaired j x).2 then 1 else 0) *
        (AdaptiveDFT.FreeFrameKernel.dst Yh k * AdaptiveDFT.FreeFrameKernel.src Xh k) := by
    intro k
    rw [Finset.sum_eq_single (selectPaired j y).2]
    · simp only [G, if_true, mul_one]
      ring
    · intro b _ hb
      simp only [G, if_neg hb]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun k _ => hsp k, ← Finset.mul_sum]
  have h2 : (2 : ℂ) ^ ((S.auxDim + 1) * f) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  simp only [sY, sX, Yh, Xh]
  ring

end
end Multiscale.Shape


