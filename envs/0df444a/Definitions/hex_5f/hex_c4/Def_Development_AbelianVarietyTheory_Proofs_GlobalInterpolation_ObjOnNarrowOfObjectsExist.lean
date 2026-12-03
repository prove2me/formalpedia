-- Prove2me | Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:08:40.356214+00:00
-- url     : https://prove2.me/theorems/5fc46fef-1ccf-5d4b-a9a0-678519e4e290
-- title:
--   Obj On Narrow Of Objects Exist
-- statement:
--   Definitions and structural lemmas for Obj On Narrow Of Objects Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
def LeastPrimeCong (H : Host R) (q0 : ℕ) : Prop :=
  ∃ r' : ℕ, IsLeast {l : ℕ | l.Prime ∧ ¬ l ∣ condE H * (H.pde - 1) * (H.pde' - 1)} r' ∧ q0 ≡ 1 [MOD r' * condE H]
def codeOf {M : ℕ} {W : Type} (c : Fin M → W) (hc : Function.Injective c) : Finset W := Finset.univ.map ⟨c, hc⟩
def codeEquiv {M : ℕ} {W : Type} (c : Fin M → W) (hc : Function.Injective c) : Fin M ≃ codeOf c hc :=
  Equiv.ofBijective (fun i => ⟨c i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hc (congrArg Subtype.val h), fun w => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 w.2
      exact ⟨i, Subtype.ext hi⟩⟩
def BsCanon {C : FC} (p : Pt C) : Prop := ∀ h t, p.ta.Gx.bs h t = Arith.bsH h t
def OffCanon : PtProp := fun D L _ X _ _ _ _ _ =>
  ∀ j, j ∉ SizeData₂.lifts D → ∀ t : G.HH D,
    X.off j (false, t) = if t ∈ D.host.TT then L.sc.b' / L.sc.x else L.sc.w'' D.R.n
def ObjExNarrow (Q : PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ Cdg x0 : ℝ,
      ∀ (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ) (a b : R.A → ℤ) (M : ℕ)
        (c : Fin M → Fin (R.k - 2) → Bool) (u0 : ℕ), s.eps = eps → x0 ≤ s.x → RankVal s R → H.CT2 = C.CT2 →
        HostGood s C8 4 c6 Cb H q0 → LeastPrimeCong H q0 → WinOK s C.GK H a b →
        M = ⌈3 * Real.exp (C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L) ^ 2 * s.x ^ C.P.CF⌉₊ → Function.Injective c → u0 < R.n →
        ∃ p : Pt C, p.L.sc = s ∧ Val C cD ch p.L ∧ HostArith p.D.host ∧ p.From H a b c u0 ∧ CanonInst p.ta.Gx ∧ p.Has Q ∧
          ChProviso_at p.L 3 ∧ p.L.TuGe ∧ (∀ u, Real.log ((p.D.mem u).A.T : ℝ) ≤ C.CTu * p.D.R.m * p.L.sc.L) ∧
          FactDGam p.D Cdg
def Common (Q : PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ Cdg x0 : ℝ,
      ∀ (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ) (a b : R.A → ℤ) (M : ℕ)
        (c : Fin M → Fin (R.k - 2) → Bool), s.eps = eps → x0 ≤ s.x → RankVal s R → H.CT2 = C.CT2 →
        HostGood s C8 4 c6 Cb H q0 → LeastPrimeCong H q0 → WinOK s C.GK H a b →
        M = ⌈3 * Real.exp (C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L) ^ 2 * s.x ^ C.P.CF⌉₊ → Function.Injective c →
        ∃ off : ℕ → ℕ → ℝ, ∀ u0 < R.n,
        ∃ p : Pt C, p.L.sc = s ∧ Val C cD ch p.L ∧ HostArith p.D.host ∧ p.From H a b c u0 ∧ BsCanon p ∧
          (∀ (j : ℕ) (t : G.HH p.D), p.ta.Gx.off j (false, t) = off j t.val) ∧ p.Has Q ∧
          ChProviso_at p.L 3 ∧ p.L.TuGe ∧ (∀ u, Real.log ((p.D.mem u).A.T : ℝ) ≤ C.CTu * p.D.R.m * p.L.sc.L) ∧
          FactDGam p.D Cdg
def EpsLe (δ : ℝ) : PtProp := fun _ L _ _ _ _ _ _ _ => L.sc.eps ≤ δ
def HostExNarrow : Prop :=
  HostExP fun _ s _ H q0 => QDq s.x s.eps 4 H.q H.d ∧ LeastPrimeCong H q0
structure Switch where

  allEps : Bool

  absCdg : Bool

  uniformThreshold : Bool

  four : Bool

  leastPrime : Bool

  thick : Bool

  thin : Bool

  meanBad : Bool

  leastOrigins : Bool

  exactHost : Bool

  canonOff : Bool
def first : Switch := ⟨false, false, false, false, false, true, true, true, true, false, true⟩
def second : Switch := ⟨true, true, true, true, true, false, false, false, false, true, false⟩
def firstNarrow : Switch := { first with four := true, leastPrime := true }
def Switch.Covers (w w' : Switch) : Prop :=
  (w'.allEps → w.allEps) ∧ (w'.absCdg → w.absCdg) ∧ (w'.uniformThreshold → w.uniformThreshold) ∧ (w.four → w'.four) ∧
  (w.leastPrime → w'.leastPrime) ∧ (w.thick → w'.thick) ∧ (w.thin → w'.thin) ∧ (w.meanBad → w'.meanBad) ∧
  (w'.meanBad → w.meanBad ∨ w'.leastOrigins) ∧ (w.leastOrigins → w'.leastOrigins) ∧ (w'.exactHost → w.exactHost) ∧
  (w'.canonOff → w.canonOff)
def HostCore (s : Scale) (C8 : ℝ) (H : Host R) (q0 : ℕ) : Prop :=
  HostVal s C8 H ∧ HostArith H ∧ 4 * H.Lw * H.T2.card ≤ R.n0 ∧ BoxW s H ∧ |GlobalTheory.EX.dlogH H| ≤ s.x ^ s.eps ∧
  Disjoint (Formalism.CyclotomicNorms.BB R.r (H.g 0)) (Formalism.CyclotomicNorms.BB R.r (H.g 1)) ∧
  (∀ i, ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (H.g i : H.E) ∧
    (π - 1) ∈ Ideal.span {((H.QS * H.q * H.d : ℕ) : 𝓞 H.E)}) ∧
  (H.pde % Nat.lcm 15 (H.QS * H.q * H.d) = 1 ∧ H.pde' % Nat.lcm 15 (H.QS * H.q * H.d) = 1) ∧
  (q0.Prime ∧ q0 % (H.QS * H.q * H.d) = 1 ∧ (q0 : ℝ) ≤ ((H.QS : ℝ) * H.q * H.d) ^ C8 ∧ q0 ≠ H.pde ∧ q0 ≠ H.pde') ∧
  H.levelPrimes = {H.g 0, H.g 1, H.pde, H.pde', q0}
def Hyp (w : Switch) (C : FC) (C5 c6 Cb : ℝ) (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ)
    (bs : R.A → R.A → R.A) : Prop :=
  H.CT2 = C.CT2 ∧ HostCore s C.P.Cpde H q0 ∧ QDq s.x s.eps (if w.four then 4 else C5) H.q H.d ∧
  (w.leastPrime → LeastPrimeCong H q0) ∧ (w.thick → H.secondSet_card_lower_bound) ∧ (w.thin → ThinOK s c6 H) ∧
  (if w.meanBad then BadOK s Cb H else FewBad H s bs) ∧ IsOrigins bs ∧ (w.leastOrigins → bs = Arith.bsH)
def BsTie {C : FC} (p : Pt C) (bs : R.A → R.A → R.A) : Prop :=
  ∀ (h t : G.HH p.D) (h' t' : R.A), h.val = h'.val → t.val = t'.val → (p.ta.Gx.bs h t).val = (bs h' t').val
def ExactHost {C : FC} (p : Pt C) (H : Host R) (u0 : ℕ) : Prop :=
  ∃ (hK : H.ccK = ⊤) (S : Finset ℕ) (hcp : ∀ l ∈ S, Nat.Coprime l H.QS), (∀ l, l ∈ S ↔ ∃ u, (p.D.mem u).A.T = l) ∧
    (⟨p.D.R, p.D.host⟩ : Σ R' : Ranks, Host R') = ⟨R, hostAt H hK (R.ofNat u0) S hcp⟩
def Body (Hy : ∀ (_ : Scale) (R : Ranks) (_ : Host R) (_ : ℕ), (R.A → R.A → R.A) → Prop)
    (exactHost canonOff : Bool) (Q : PtProp) (C : FC) (eps cD ch Cdg x0 : ℝ) : Prop :=
  ∀ (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ) (bs : R.A → R.A → R.A)
    (a b : R.A → ℤ) (M : ℕ) (c : Fin M → Fin (R.k - 2) → Bool), s.eps = eps → x0 ≤ s.x → RankVal s R →
    Hy s R H q0 bs → WinOK s C.GK H a b →
    M = ⌈3 * Real.exp (C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L) ^ 2 * s.x ^ C.P.CF⌉₊ → Function.Injective c →
    ∃ off : ℕ → ℕ → ℝ, ∀ u0 < R.n,
      ∃ p : Pt C, p.L.sc = s ∧ Val C cD ch p.L ∧ HostArith p.D.host ∧ p.From H a b c u0 ∧ BsTie p bs ∧
        (∀ (j : ℕ) (t : G.HH p.D), p.ta.Gx.off j (false, t) = off j t.val) ∧
        (exactHost → ExactHost p H u0) ∧ (canonOff → p.Has OffCanon) ∧ p.Has Q ∧
        ChProviso_at p.L 3 ∧ p.L.TuGe ∧ (∀ u, Real.log ((p.D.mem u).A.T : ℝ) ≤ C.CTu * p.D.R.m * p.L.sc.L) ∧
        FactDGam p.D Cdg
def Scheme (w : Switch) (Q : PtProp) : Prop :=
  ∃ ε0 Cabs : ℝ, 0 < ε0 ∧ (w.allEps → 1 / 52 ≤ ε0) ∧ 0 < Cabs ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 →
    ∀ C8 : ℝ, 1 ≤ C8 → ∃ Kabs : TransportedAlt, ∀ C5 c6 Cb : ℝ, ∃ K0 : TransportedAlt, (w.uniformThreshold → K0 = Kabs) ∧
      ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ Cdg x0 : ℝ,
        (w.absCdg → Cdg = Cabs) ∧ Body (Hyp w C C5 c6 Cb) w.exactHost w.canonOff Q C eps cD ch Cdg x0
abbrev HostProp : Type 1 := ∀ (_ : Scale) (R : Ranks) (_ : Host R) (_ : ℕ), Prop
def ObjOn (P : HostProp) (Q : PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ Cdg x0 : ℝ,
      ∀ (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ) (a b : R.A → ℤ) (M : ℕ)
        (c : Fin M → Fin (R.k - 2) → Bool) (u0 : ℕ), s.eps = eps → x0 ≤ s.x → RankVal s R → H.CT2 = C.CT2 →
        HostGood s C8 C5 c6 Cb H q0 → P s R H q0 → WinOK s C.GK H a b →
        M = ⌈3 * Real.exp (C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L) ^ 2 * s.x ^ C.P.CF⌉₊ → Function.Injective c → u0 < R.n →
        ∃ p : Pt C, p.L.sc = s ∧ Val C cD ch p.L ∧ HostArith p.D.host ∧ p.From H a b c u0 ∧ CanonInst p.ta.Gx ∧ p.Has Q ∧
          ChProviso_at p.L 3 ∧ p.L.TuGe ∧ (∀ u, Real.log ((p.D.mem u).A.T : ℝ) ≤ C.CTu * p.D.R.m * p.L.sc.L) ∧
          FactDGam p.D Cdg
def NarrowHost : HostProp := fun s _ H q0 => QDq s.x s.eps 4 H.q H.d ∧ LeastPrimeCong H q0
def OtherHost : HostProp := fun s R H q0 => ¬ NarrowHost s R H q0
end GlobalTheory.ObjExCompare
end


