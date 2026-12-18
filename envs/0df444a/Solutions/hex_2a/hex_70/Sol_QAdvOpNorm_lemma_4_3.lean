-- Prove2me | solution 1 for QAdvOpNorm.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:27:21.83432+00:00
-- url     : https://prove2.me/submissions/77889a39-e38a-4f93-a895-2e8d3032be77

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix QAdvOpNorm WithLp
open scoped ComplexOrder

namespace CY
section SaltId

variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K) {T : ℕ} {A : Type} [Fintype A]
  [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)

/-- salt-preserving matrices on `(Fin K × C) × SaltPub` -/
def SPc (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ) : Prop :=
  ∀ x y, x.1.1 ≠ y.1.1 → X x y = 0

/-- salt-preserving matrices on the joint register -/
def SPf (w : Fin K → ℂ) (X : Matrix (Full (saltedWith G K hK w) alg)
    (Full (saltedWith G K hK w) alg) ℂ) : Prop :=
  ∀ x y, x.2.2.1.1 ≠ y.2.2.1.1 → X x y = 0

variable {G K hK alg}

lemma SPc.mul {X Y : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ}
    (hX : SPc G K X) (hY : SPc G K Y) : SPc G K (X * Y) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hk : x.1.1 = k.1.1
  · rw [hY k y (by rw [← hk]; exact hxy), mul_zero]
  · rw [hX x k hk, zero_mul]

lemma SPc.diag (d : (Fin K × G.C) × SaltPub G K → ℂ) : SPc G K (diagonal d) := by
  intro x y hxy
  rw [diagonal_apply_ne]
  intro h; exact hxy (by rw [h])

lemma SPc.runTo {t : ℕ} (c : QCirc (saltSpace Ω K hK) ((Fin K × G.C) × SaltPub G K) t)
    (hU : ∀ i, SPc G K (c.U i)) (H : (saltSpace Ω K hK).F) (k : ℕ) : SPc G K (c.runTo H k) := by
  induction k with
  | zero => exact hU 0
  | succ k ih => exact ((hU (k+1)).mul (SPc.diag _)).mul ih

lemma SPc_saltLift {t : ℕ} (c : QCirc Ω (G.C × G.Pub) t) (i : ℕ) :
    SPc G K ((saltLiftCirc G K hK c).U i) := by
  intro x y hxy
  simp only [saltLiftCirc]
  rw [if_neg]; intro h; exact hxy h.1

lemma SPc_saltIface (i : ℕ) : SPc G K ((saltIface G K hK).U i) := by
  intro x y hxy
  simp only [saltIface]
  rw [if_neg]; intro h; exact hxy h.1

variable (w : Fin K → ℂ)

lemma SPf.mul {X Y : Matrix (Full (saltedWith G K hK w) alg) (Full (saltedWith G K hK w) alg) ℂ}
    (hX : SPf G K hK alg w X) (hY : SPf G K hK alg w Y) : SPf G K hK alg w (X * Y) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hk : x.2.2.1.1 = k.2.2.1.1
  · rw [hY k y (by rw [← hk]; exact hxy), mul_zero]
  · rw [hX x k hk, zero_mul]

lemma SPf_liftG (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (hX : SPc G K X) : SPf G K hK alg w (liftG (saltedWith G K hK w) alg X) := by
  intro x y hxy
  simp only [liftG]
  split_ifs
  · exact hX _ _ hxy
  · rfl

lemma SPf_liftCtrl (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (hX : SPc G K X) (b : A × alg.W → Bool) :
    SPf G K hK alg w (liftCtrl (saltedWith G K hK w) alg X b) := by
  intro x y hxy
  simp only [liftCtrl]
  split_ifs with h1 h2 h3
  · exact hX _ _ hxy
  · exact absurd (by rw [h3]) hxy
  · rfl
  · rfl

lemma SPf_liftA (Y : Matrix (SaltPub G K × A × alg.W) (SaltPub G K × A × alg.W) ℂ) :
    SPf G K hK alg w (liftA (saltedWith G K hK w) alg Y) := by
  intro x y hxy
  simp only [liftA]
  rw [if_neg]; intro h; exact hxy (by rw [h])

lemma SPf_advRunTo (H : (saltSpace Ω K hK).F) (k : ℕ) :
    SPf G K hK alg w (advRunTo (saltedWith G K hK w) alg H k) := by
  induction k with
  | zero => exact SPf_liftA w _
  | succ k ih =>
    refine ((SPf_liftA w _).mul w (SPf_liftCtrl w _ ?_ _)).mul w ih
    exact SPc.runTo _ (SPc_saltIface) H 1

lemma SPf_jointU (H : (saltSpace Ω K hK).F) :
    SPf G K hK alg w (jointU (saltedWith G K hK w) alg H) := by
  refine ((SPf_liftG w _ ?_).mul w (SPf_advRunTo w H _)).mul w (SPf_liftG w _ ?_)
  · exact SPc.runTo _ (SPc_saltLift _) H _
  · exact SPc.runTo _ (SPc_saltLift _) H _

lemma SPf_conjTranspose {X : Matrix (Full (saltedWith G K hK w) alg)
    (Full (saltedWith G K hK w) alg) ℂ} (hX : SPf G K hK alg w X) : SPf G K hK alg w Xᴴ := by
  intro x y hxy
  rw [conjTranspose_apply, hX y x (Ne.symm hxy), star_zero]

lemma SPf_diag (d : Full (saltedWith G K hK w) alg → ℂ) : SPf G K hK alg w (diagonal d) := by
  intro x y hxy
  rw [diagonal_apply_ne]
  intro h; exact hxy (by rw [h])

lemma SPf_sandwich (H : (saltSpace Ω K hK).F) (d : Full (saltedWith G K hK w) alg → ℂ) :
    SPf G K hK alg w ((jointU (saltedWith G K hK w) alg H)ᴴ * diagonal d *
      jointU (saltedWith G K hK w) alg H) :=
  ((SPf_conjTranspose w (SPf_jointU w H)).mul w (SPf_diag w d)).mul w (SPf_jointU w H)

end SaltId
end CY

namespace CZ

section Gen

lemma sum_supp {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (j : β → α)
    (hj : Function.Injective j) (f : α → ℂ) (hf : ∀ a, (∀ b, j b ≠ a) → f a = 0) :
    ∑ a, f a = ∑ b, f (j b) := by
  have h1 : ∑ b, f (j b) = ∑ a ∈ Finset.univ.image j, f a :=
    (Finset.sum_image (fun x _ y _ h => hj h)).symm
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  apply hf
  intro b hb
  exact ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)

lemma blockU {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype β] [DecidableEq β] (e : ι ≃ κ × β) (B : κ → Matrix β β ℂ)
    (hB : ∀ k, B k * star (B k) = 1) (M : Matrix ι ι ℂ)
    (hM : ∀ r c, M r c = if (e r).1 = (e c).1 then B (e r).1 (e r).2 (e c).2 else 0) :
    M ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  ext r c
  rw [mul_apply, one_apply]
  simp only [star_apply, hM]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (e r).1]
  · by_cases hk : (e c).1 = (e r).1
    · have h1 := congrFun (congrFun (hB (e r).1) (e r).2) (e c).2
      rw [mul_apply, one_apply] at h1
      simp only [star_apply] at h1
      simp only [hk, if_true]
      rw [h1]
      by_cases h2 : r = c
      · subst h2; simp
      · rw [if_neg h2, if_neg]
        intro h3; apply h2; apply e.injective; exact Prod.ext hk.symm h3
    · simp only [if_true, hk, if_false, star_zero, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      intro h2; apply hk; rw [h2]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

lemma diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (hd : ∀ i, d i * star (d i) = 1) : diagonal d ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, one_apply, Pi.star_apply]
  split_ifs with h
  · subst h; exact hd i
  · rfl

lemma omega_norm (m k : ℕ) : ‖omega m k‖ = 1 := by
  unfold omega
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (m : ℂ) =
    ((2 * Real.pi * k / m : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma omega_mul_star' (m k : ℕ) : omega m k * star (omega m k) = 1 := by
  have h := Complex.mul_conj (omega m k)
  rw [Complex.normSq_eq_norm_sq, omega_norm] at h
  change omega m k * (starRingEnd ℂ) (omega m k) = 1
  rw [h]; simp

lemma phase_mul_star (Ωs : OracleSpace) (H : Ωs.F) (xu : Ωs.X × Fin Ωs.m) :
    Ωs.phase H xu * star (Ωs.phase H xu) = 1 := omega_mul_star' _ _

end Gen

abbrev EE (Ωs : OracleSpace) (K : ℕ) : Type := Fin K × Fin K × (Ωs.X × Fin Ωs.m)

section BlockSE

variable {Ωs : OracleSpace} (G : Game Ωs) (K : ℕ)

def BlockSE (Y : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (B : Fin K → EE Ωs K → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) : Prop :=
  ∀ (s1 : Fin K) (c : G.C) (e : EE Ωs K) (p : G.Pub) (s1' : Fin K) (c' : G.C) (e' : EE Ωs K)
    (p' : G.Pub), Y ((s1, c), (e, p)) ((s1', c'), (e', p')) =
      if s1 = s1' ∧ e = e' then B s1 e (c, p) (c', p') else 0

variable {G K}

lemma BlockSE.mul {Y1 Y2 : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ}
    {B1 B2 : Fin K → EE Ωs K → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (h1 : BlockSE G K Y1 B1) (h2 : BlockSE G K Y2 B2) :
    BlockSE G K (Y1 * Y2) (fun s1 e => B1 s1 e * B2 s1 e) := by
  unfold BlockSE at h1 h2 ⊢
  intro s1 c e p s1' c' e' p'
  rw [mul_apply]
  rw [sum_supp (fun q : G.C × G.Pub => (((s1, q.1), (e, q.2)) : (Fin K × G.C) × SaltPub G K))
    (fun q q' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.2 h.2.2)]
  · simp only [h1, h2, true_and, and_self, if_true, Prod.mk.eta]
    by_cases hh : s1 = s1' ∧ e = e'
    · obtain ⟨rfl, rfl⟩ := hh
      simp only [and_self, if_true]
      rw [mul_apply]
    · simp only [hh, if_false, mul_zero, Finset.sum_const_zero]
  · intro m hm
    obtain ⟨⟨s2, c2⟩, ⟨e2, p2⟩⟩ := m
    rw [h1]
    rw [if_neg, zero_mul]
    rintro ⟨hs, he⟩
    apply hm (c2, p2)
    rw [hs, he]

lemma BlockSE.diag (d' : Fin K → EE Ωs K → G.C × G.Pub → ℂ) :
    BlockSE G K (diagonal fun z : (Fin K × G.C) × SaltPub G K => d' z.1.1 z.2.1 (z.1.2, z.2.2))
      (fun s1 e => diagonal (d' s1 e)) := by
  intro s1 c e p s1' c' e' p'
  simp only [diagonal_apply, Prod.mk.injEq]
  by_cases h1 : s1 = s1' <;> by_cases h2 : e = e' <;> by_cases h3 : c = c' <;>
    by_cases h4 : p = p' <;> simp [h1, h2, h3, h4]

lemma BlockSE.congr {Y Y' : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ}
    {B B' : Fin K → EE Ωs K → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (h : BlockSE G K Y B) (hY : Y = Y') (hB : B = B') : BlockSE G K Y' B' := by
  subst hY; subst hB; exact h

variable (hK : 0 < K)

lemma saltLift_block {t : ℕ} (c : QCirc Ωs (G.C × G.Pub) t) (H : (saltSpace Ωs K hK).F)
    (k : ℕ) : BlockSE G K ((saltLiftCirc G K hK c).runTo H k) (fun s1 _ => c.runTo (H s1) k) := by
  induction k with
  | zero =>
    intro s1 c0 e p s1' c0' e' p'
    simp only [QCirc.runTo, saltLiftCirc, Prod.mk.injEq]
  | succ k ih =>
    have hU : ∀ i, BlockSE G K ((saltLiftCirc G K hK c).U i) (fun _ _ => c.U i) := by
      intro i s1 c0 e p s1' c0' e' p'
      simp only [saltLiftCirc, Prod.mk.injEq]
    have hP : BlockSE G K ((saltSpace Ωs K hK).phaseOp ((saltLiftCirc G K hK c).q k) H)
        (fun s1 _ => Ωs.phaseOp (c.q k) (H s1)) :=
      BlockSE.diag (fun s1 _ q => Ωs.phase (H s1) (c.q k q))
    exact ((hU (k+1)).mul hP).mul ih

/-- the block of the salted interface -/
noncomputable def ifB (H : (saltSpace Ωs K hK).F) (s1 : Fin K) (e : EE Ωs K) :
    Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ :=
  if e.2.1 = s1 then G.iface.run (H s1) else (Ωs.phase (H e.2.1) e.2.2) • (1 : Matrix _ _ ℂ)

lemma saltIface_block (H : (saltSpace Ωs K hK).F) :
    BlockSE G K ((saltIface G K hK).run H) (ifB (G := G) hK H) := by
  have hU : ∀ i, BlockSE G K ((saltIface G K hK).U i)
      (fun s1 e => if e.2.1 = s1 then G.iface.U i else 1) := by
    intro i s1 c0 e p s1' c0' e' p'
    simp only [saltIface, Prod.mk.injEq]
    by_cases h1 : s1 = s1' <;> by_cases h2 : e = e' <;> simp only [h1, h2, and_true, and_false,
      if_false, if_true, true_and]
    by_cases h3 : e'.2.1 = s1' <;> simp only [h3, if_true, if_false, one_apply, Prod.mk.injEq]
  have hP : BlockSE G K ((saltSpace Ωs K hK).phaseOp ((saltIface G K hK).q 0) H)
      (fun s1 e => diagonal fun q => if e.2.1 = s1 then Ωs.phase (H s1) (G.iface.q 0 q)
        else Ωs.phase (H e.2.1) e.2.2) := by
    refine BlockSE.congr (BlockSE.diag (fun s1 e q => if e.2.1 = s1 then
      Ωs.phase (H s1) (G.iface.q 0 q) else Ωs.phase (H e.2.1) e.2.2)) ?_ rfl
    unfold OracleSpace.phaseOp
    congr 1
    funext z
    simp only [saltIface]
    split_ifs <;> rfl
  have h := ((hU 1).mul hP).mul (hU 0)
  refine BlockSE.congr h rfl ?_
  funext s1 e
  unfold ifB
  by_cases he : e.2.1 = s1
  · simp only [he, if_true]
    rfl
  · simp only [he, if_false, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.smul_one_eq_diagonal]

end BlockSE

end CZ

namespace CZ

abbrev Rs (Ω : BaseModel) (K : ℕ) (s : Fin K) : Type := {t : Fin K // t ≠ s} → Ω.space.F

instance instDecRs (Ω : BaseModel) (K : ℕ) (s : Fin K) : DecidableEq (Rs Ω K s) := inferInstance
instance instFinRs (Ω : BaseModel) (K : ℕ) (s : Fin K) : Fintype (Rs Ω K s) := inferInstance
instance instDecEE (Ωs : OracleSpace) (K : ℕ) : DecidableEq (EE Ωs K) := inferInstance
instance instFinEE (Ωs : OracleSpace) (K : ℕ) : Fintype (EE Ωs K) := inferInstance

section Sim

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (s : Fin K) {T : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)
  (Aux : Type) [Fintype Aux] [DecidableEq Aux]

noncomputable def comb (h : Ω.space.F) (R : Rs Ω K s) : Fin K → Ω.space.F :=
  (Equiv.funSplitAt s Ω.space.F).symm (h, R)

lemma comb_self (h : Ω.space.F) (R : Rs Ω K s) : comb Ω K s h R s = h := by
  simp [comb, Equiv.funSplitAt, Equiv.piSplitAt]

lemma comb_ne (h : Ω.space.F) (R : Rs Ω K s) (t : Fin K) (ht : t ≠ s) :
    comb Ω K s h R t = R ⟨t, ht⟩ := by
  simp [comb, Equiv.funSplitAt, Equiv.piSplitAt, ht]

lemma comb_restrict (h : Ω.space.F) (R : Rs Ω K s) :
    (fun t : {t : Fin K // t ≠ s} => comb Ω K s h R t.1) = R := by
  funext t; exact comb_ne Ω K s h R t.1 t.2

lemma comb_update (h h' : Ω.space.F) (R : Rs Ω K s) :
    Function.update (comb Ω K s h R) s h' = comb Ω K s h' R := by
  funext t
  by_cases ht : t = s
  · subst ht; rw [Function.update_self, comb_self]
  · rw [Function.update_of_ne ht, comb_ne Ω K s h R t ht, comb_ne Ω K s h' R t ht]

/-- the direct-query phase factor applied after call `i − 1` (`i ≥ 1`) -/
noncomputable def dfac (i : ℕ) (H : Fin K → Ω.space.F) (z : SaltPub G K × A × alg.W) : ℂ :=
  if i = 0 then 1 else
    if z.1.1.2.1 = s then 1 else
      if alg.ctrl (i - 1) (z.2.1, z.2.2) = true then Ω.space.phase (H z.1.1.2.1) z.1.1.2.2 else 1

lemma dfac_unit (i : ℕ) (H : Fin K → Ω.space.F) (z : SaltPub G K × A × alg.W) :
    dfac Ω G K s alg i H z * star (dfac Ω G K s alg i H z) = 1 := by
  unfold dfac
  split_ifs <;> first | exact phase_mul_star _ _ _ | simp

lemma dfac_comb (i : ℕ) (h h' : Ω.space.F) (R : Rs Ω K s) :
    dfac Ω G K s alg i (comb Ω K s h R) = dfac Ω G K s alg i (comb Ω K s h' R) := by
  funext z
  unfold dfac
  by_cases hz : z.1.1.2.1 = s
  · simp [hz]
  · simp only [hz, if_false]
    rw [comb_ne Ω K s h R _ hz, comb_ne Ω K s h' R _ hz]

abbrev SimReg : Type := G.Pub × (Rs Ω K s × A × Aux) × (alg.W × EE Ω.space K)

/-- the embedded adversary unitary -/
def Uemb (i : ℕ) : Matrix (SimReg Ω G K s alg Aux) (SimReg Ω G K s alg Aux) ℂ :=
  fun r c => if r.2.1.1 = c.2.1.1 ∧ r.2.1.2.2 = c.2.1.2.2 then
    alg.U i ((r.2.2.2, r.1), r.2.1.2.1, r.2.2.1) ((c.2.2.2, c.1), c.2.1.2.1, c.2.2.1) else 0

/-- the embedded direct-query phases -/
noncomputable def Demb (i : ℕ) : Matrix (SimReg Ω G K s alg Aux) (SimReg Ω G K s alg Aux) ℂ :=
  diagonal fun r => dfac Ω G K s alg i (comb Ω K s (Classical.arbitrary _) r.2.1.1)
    ((r.2.2.2, r.1), r.2.1.2.1, r.2.2.1)

/-- the base-game simulation of a salted online algorithm at challenge salt `s` -/
noncomputable def simAlg : OnlineAlg G.Pub T (Rs Ω K s × A × Aux) where
  W := alg.W × EE Ω.space K
  w0 := (alg.w0, (s, s, Ω.space.q0))
  t := alg.t
  ht := alg.ht
  U := fun i => Uemb Ω G K s alg Aux i * Demb Ω G K s alg Aux i
  ctrl := fun k aw => alg.ctrl k (aw.1.2.1, aw.2.1) && decide (aw.2.2.2.1 = s)

def eqvU : SimReg Ω G K s alg Aux ≃ (Rs Ω K s × Aux) × (SaltPub G K × A × alg.W) where
  toFun r := ((r.2.1.1, r.2.1.2.2), ((r.2.2.2, r.1), r.2.1.2.1, r.2.2.1))
  invFun q := (q.2.1.2, (q.1.1, q.2.2.1, q.1.2), (q.2.2.2, q.2.1.1))
  left_inv r := rfl
  right_inv q := rfl

lemma simAlg_WF (halg : alg.WF) : (simAlg Ω G K s alg Aux (T := T)).WF := by
  intro i hi
  have hU : Uemb Ω G K s alg Aux i ∈ unitaryGroup _ ℂ := by
    apply blockU (eqvU Ω G K s alg Aux) (fun _ => alg.U i)
      (fun _ => (mem_unitaryGroup_iff).mp (halg i hi))
    intro r c
    simp only [Uemb, eqvU, Equiv.coe_fn_mk, Prod.mk.injEq]
  have hD : Demb Ω G K s alg Aux i ∈ unitaryGroup _ ℂ :=
    diag_unitary _ (fun r => dfac_unit Ω G K s alg i _ _)
  exact Submonoid.mul_mem _ hU hD

end Sim

end CZ

namespace CZ

section CorrS

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K) {T : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)
  (Aux : Type) [Fintype Aux] [DecidableEq Aux]

abbrev QQ : Type := A × alg.W × EE Ω.space K × G.C × G.Pub

def inS (q : QQ Ω G K alg) : Full (saltedFixed G K hK s) alg :=
  (q.1, (q.2.1, ((s, q.2.2.2.1), (q.2.2.1, q.2.2.2.2))))

def inB (k : Rs Ω K s × Aux) (q : QQ Ω G K alg) : Full G (simAlg Ω G K s alg Aux) :=
  ((k.1, q.1, k.2), ((q.2.1, q.2.2.1), (q.2.2.2.1, q.2.2.2.2)))

def eB : (Rs Ω K s × Aux) × QQ Ω G K alg ≃ Full G (simAlg Ω G K s alg Aux) where
  toFun kq := inB Ω G K s alg Aux kq.1 kq.2
  invFun m := ((m.1.1, m.1.2.2), (m.1.2.1, m.2.1.1, m.2.1.2, m.2.2.1, m.2.2.2))
  left_inv kq := rfl
  right_inv m := rfl

lemma eB_apply (kq : (Rs Ω K s × Aux) × QQ Ω G K alg) :
    eB Ω G K s alg Aux kq = inB Ω G K s alg Aux kq.1 kq.2 := rfl

lemma inB_inj {k k' : Rs Ω K s × Aux} {q q' : QQ Ω G K alg}
    (h : inB Ω G K s alg Aux k q = inB Ω G K s alg Aux k' q') : k = k' ∧ q = q' := by
  have := (eB Ω G K s alg Aux).injective (a₁ := (k, q)) (a₂ := (k', q')) h
  exact Prod.mk.inj this

lemma inS_inj : Function.Injective (inS Ω G K hK s alg) := by
  intro q q' h
  have h1 := congrArg (fun m : Full (saltedFixed G K hK s) alg => m.1) h
  have h2 := congrArg (fun m : Full (saltedFixed G K hK s) alg => m.2.1) h
  have h3 := congrArg (fun m : Full (saltedFixed G K hK s) alg => m.2.2.1.2) h
  have h4 := congrArg (fun m : Full (saltedFixed G K hK s) alg => m.2.2.2.1) h
  have h5 := congrArg (fun m : Full (saltedFixed G K hK s) alg => m.2.2.2.2) h
  simp only [inS] at h1 h2 h3 h4 h5
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h4 (Prod.ext h3 h5)))

lemma inS_salt (m : Full (saltedFixed G K hK s) alg) (hm : ∀ q, inS Ω G K hK s alg q ≠ m) :
    m.2.2.1.1 ≠ s := by
  intro hs
  apply hm (m.1, m.2.1, m.2.2.2.1, m.2.2.1.2, m.2.2.2.2)
  obtain ⟨a, w, ⟨s1, c⟩, ⟨e, p⟩⟩ := m
  simp only at hs
  subst hs
  rfl

def SPS (X : Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ) :
    Prop :=
  ∀ m m' : Full (saltedFixed G K hK s) alg, m.2.2.1.1 ≠ m'.2.2.1.1 → X m m' = 0

def Corr (h : Ω.space.F)
    (X' : Matrix (Full G (simAlg Ω G K s alg Aux)) (Full G (simAlg Ω G K s alg Aux)) ℂ)
    (XS : (Fin K → Ω.space.F) →
      Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ) : Prop :=
  ∀ (k k' : Rs Ω K s × Aux) (q q' : QQ Ω G K alg),
    X' (inB Ω G K s alg Aux k q) (inB Ω G K s alg Aux k' q') =
      if k = k' then XS (comb Ω K s h k.1) (inS Ω G K hK s alg q) (inS Ω G K hK s alg q')
      else 0

variable {Ω G K hK s alg Aux}

lemma Corr.mul {h : Ω.space.F}
    {X' Y' : Matrix (Full G (simAlg Ω G K s alg Aux)) (Full G (simAlg Ω G K s alg Aux)) ℂ}
    {XS YS : (Fin K → Ω.space.F) →
      Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ}
    (hX : Corr Ω G K hK s alg Aux h X' XS) (hY : Corr Ω G K hK s alg Aux h Y' YS)
    (hSP : ∀ H, SPS Ω G K hK s alg (XS H)) :
    Corr Ω G K hK s alg Aux h (X' * Y') (fun H => XS H * YS H) := by
  unfold Corr at hX hY ⊢
  intro k k' q q'
  rw [mul_apply, ← Equiv.sum_comp (eB Ω G K s alg Aux), Fintype.sum_prod_type]
  simp only [eB_apply, hX, hY]
  rw [Finset.sum_eq_single k]
  · by_cases hk : k = k'
    · subst hk
      simp only [eq_self_iff_true, if_true]
      rw [mul_apply]
      symm
      rw [sum_supp (inS Ω G K hK s alg) (inS_inj Ω G K hK s alg)]
      intro m hm
      have hs := inS_salt Ω G K hK s alg m hm
      rw [hSP _ _ _ (by simp only [inS]; exact Ne.symm hs), zero_mul]
    · simp [hk]
  · intro k'' _ hk''
    simp [Ne.symm hk'']
  · intro hk; exact absurd (Finset.mem_univ _) hk

lemma Corr.conjT {h : Ω.space.F}
    {X' : Matrix (Full G (simAlg Ω G K s alg Aux)) (Full G (simAlg Ω G K s alg Aux)) ℂ}
    {XS : (Fin K → Ω.space.F) →
      Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ}
    (hX : Corr Ω G K hK s alg Aux h X' XS) :
    Corr Ω G K hK s alg Aux h X'ᴴ (fun H => (XS H)ᴴ) := by
  unfold Corr at hX ⊢
  intro k k' q q'
  rw [conjTranspose_apply, hX]
  by_cases hk : k = k'
  · subst hk; simp [conjTranspose_apply]
  · simp [hk, Ne.symm hk]

lemma Corr.congr {h : Ω.space.F}
    {X' : Matrix (Full G (simAlg Ω G K s alg Aux)) (Full G (simAlg Ω G K s alg Aux)) ℂ}
    {XS XS' : (Fin K → Ω.space.F) →
      Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ}
    (hX : Corr Ω G K hK s alg Aux h X' XS)
    (he : ∀ H q q', XS H (inS Ω G K hK s alg q) (inS Ω G K hK s alg q') =
      XS' H (inS Ω G K hK s alg q) (inS Ω G K hK s alg q')) :
    Corr Ω G K hK s alg Aux h X' XS' := by
  unfold Corr at hX ⊢
  intro k k' q q'
  rw [hX, he]

lemma Corr.diag {h : Ω.space.F} (d' : Full G (simAlg Ω G K s alg Aux) → ℂ)
    (dS : Full (saltedFixed G K hK s) alg → ℂ)
    (hd : ∀ k q, d' (inB Ω G K s alg Aux k q) = dS (inS Ω G K hK s alg q)) :
    Corr Ω G K hK s alg Aux h (diagonal d') (fun _ => diagonal dS) := by
  unfold Corr
  intro k k' q q'
  simp only [diagonal_apply]
  by_cases hk : k = k'
  · subst hk
    by_cases hq : q = q'
    · subst hq; simp [hd]
    · rw [if_neg (fun h => hq (inB_inj Ω G K s alg Aux h).2), if_pos rfl,
        if_neg (fun h => hq (inS_inj Ω G K hK s alg h))]
  · rw [if_neg (fun h => hk (inB_inj Ω G K s alg Aux h).1), if_neg hk]

end CorrS

end CZ

namespace CZ

section Blocks

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K) {T : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)
  (Aux : Type) [Fintype Aux] [DecidableEq Aux]

noncomputable def dsalt (i : ℕ) (H : Fin K → Ω.space.F) (m : Full (saltedFixed G K hK s) alg) : ℂ :=
  if i = 0 then 1 else
    if m.2.2.2.1.2.1 = m.2.2.1.1 then 1 else
      if alg.ctrl (i - 1) (m.1, m.2.1) = true then
        Ω.space.phase (H m.2.2.2.1.2.1) m.2.2.2.1.2.2 else 1

noncomputable def DS (i : ℕ) (H : Fin K → Ω.space.F) :
    Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ :=
  diagonal (dsalt Ω G K hK s alg i H)

noncomputable def ZS (k : ℕ) (H : Fin K → Ω.space.F) :
    Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ :=
  fun r c => if r.1 = c.1 ∧ r.2.1 = c.2.1 ∧ r.2.2.1.1 = c.2.2.1.1 ∧ r.2.2.2.1 = c.2.2.2.1 then
    (if alg.ctrl k (r.1, r.2.1) = true ∧ r.2.2.2.1.2.1 = r.2.2.1.1 then
      G.iface.run (H r.2.2.1.1) (r.2.2.1.2, r.2.2.2.2) (c.2.2.1.2, c.2.2.2.2)
    else if r.2.2.1.2 = c.2.2.1.2 ∧ r.2.2.2.2 = c.2.2.2.2 then 1 else 0) else 0

lemma sps_ZS (k : ℕ) (H : Fin K → Ω.space.F) : SPS Ω G K hK s alg (ZS Ω G K hK s alg k H) := by
  intro m m' hm
  unfold ZS
  rw [if_neg]
  intro h; exact hm h.2.2.1

lemma sps_mul {X Y : Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ}
    (hX : SPS Ω G K hK s alg X) (hY : SPS Ω G K hK s alg Y) : SPS Ω G K hK s alg (X * Y) :=
  CY.SPf.mul (fun s' => if s' = s then (1 : ℂ) else 0) hX hY

lemma sps_diag (d : Full (saltedFixed G K hK s) alg → ℂ) : SPS Ω G K hK s alg (diagonal d) :=
  CY.SPf_diag (fun s' => if s' = s then (1 : ℂ) else 0) d

lemma sps_liftA (Y : Matrix (SaltPub G K × A × alg.W) (SaltPub G K × A × alg.W) ℂ) :
    SPS Ω G K hK s alg (liftA (saltedFixed G K hK s) alg Y) :=
  CY.SPf_liftA (fun s' => if s' = s then (1 : ℂ) else 0) Y

lemma sps_conjT {X : Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ}
    (hX : SPS Ω G K hK s alg X) : SPS Ω G K hK s alg Xᴴ :=
  CY.SPf_conjTranspose (fun s' => if s' = s then (1 : ℂ) else 0) hX

lemma sps_joint (H : Fin K → Ω.space.F) :
    SPS Ω G K hK s alg (jointU (saltedFixed G K hK s) alg H) :=
  CY.SPf_jointU (fun s' => if s' = s then (1 : ℂ) else 0) H

lemma sps_adv (H : Fin K → Ω.space.F) (n : ℕ) :
    SPS Ω G K hK s alg (advRunTo (saltedFixed G K hK s) alg H n) :=
  CY.SPf_advRunTo (fun s' => if s' = s then (1 : ℂ) else 0) H n

lemma sps_liftG_verify (H : Fin K → Ω.space.F) :
    SPS Ω G K hK s alg (liftG (saltedFixed G K hK s) alg ((saltLiftCirc G K hK G.verify).run H)) :=
  CY.SPf_liftG (fun s' => if s' = s then (1 : ℂ) else 0) _
    (CY.SPc.runTo _ (CY.SPc_saltLift _) H _)

lemma corr_liftA (h : Ω.space.F) (i : ℕ) :
    Corr Ω G K hK s alg Aux h
      (liftA G (simAlg Ω G K s alg Aux) ((simAlg Ω G K s alg Aux).U i))
      (fun H => liftA (saltedFixed G K hK s) alg (alg.U i) * DS Ω G K hK s alg i H) := by
  unfold Corr
  intro k k' q q'
  obtain ⟨R, x⟩ := k
  obtain ⟨R', x'⟩ := k'
  obtain ⟨a, w, e, c, p⟩ := q
  obtain ⟨a', w', e', c', p'⟩ := q'
  simp only [inB, inS, liftA, simAlg, Uemb, Demb, DS, mul_diagonal]
  by_cases hk : R = R' ∧ x = x'
  · obtain ⟨rfl, rfl⟩ := hk
    have hd : dfac Ω G K s alg i (comb Ω K s (Classical.arbitrary _) R) ((e', p'), a', w') =
        dsalt Ω G K hK s alg i (comb Ω K s h R) (a', (w', ((s, c'), (e', p')))) := by
      rw [dfac_comb Ω G K s alg i (Classical.arbitrary _) h R]; rfl
    simp only [and_self, if_true, hd, true_and]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by rw [h1])
    · exfalso; exact h1 (congrArg Prod.snd h2)
    · simp
  · have hk' : ¬ (R, x) = (R', x') := fun h2 => hk (Prod.mk.inj h2)
    simp only [hk, hk', if_false, zero_mul, ite_self]

lemma corr_liftCtrl (h : Ω.space.F) (k0 : ℕ) :
    Corr Ω G K hK s alg Aux h
      (liftCtrl G (simAlg Ω G K s alg Aux) (G.iface.run h) ((simAlg Ω G K s alg Aux).ctrl k0))
      (ZS Ω G K hK s alg k0) := by
  unfold Corr
  intro k k' q q'
  obtain ⟨R, x⟩ := k
  obtain ⟨R', x'⟩ := k'
  obtain ⟨a, w, e, c, p⟩ := q
  obtain ⟨a', w', e', c', p'⟩ := q'
  simp only [inB, inS, liftCtrl, simAlg, ZS, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, comb_self, true_and]
  by_cases h1 : R = R' <;> by_cases h2 : x = x' <;> by_cases h3 : a = a' <;>
    by_cases h4 : w = w' <;> by_cases h5 : e = e' <;> simp [h1, h2, h3, h4, h5] <;> rfl

lemma tup_eq_iff (s1 s1' : Fin K) (c0 c0' : G.C) (e e' : EE Ω.space K) (p p' : G.Pub) :
    ((((s1, c0), (e, p)) : (saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub) =
      ((s1', c0'), (e', p'))) ↔ (s1 = s1' ∧ c0 = c0') ∧ (e = e' ∧ p = p') := by
  show (((s1, c0), (e, p)) : (Fin K × G.C) × SaltPub G K) = ((s1', c0'), (e', p')) ↔ _
  simp only [Prod.mk.injEq]

lemma DS_ZS (k0 : ℕ) (H : Fin K → Ω.space.F) :
    DS Ω G K hK s alg (k0 + 1) H * ZS Ω G K hK s alg k0 H =
      liftCtrl (saltedFixed G K hK s) alg ((saltIface G K hK).run H) (alg.ctrl k0) := by
  have hb := saltIface_block (G := G) hK H
  ext r c
  obtain ⟨a, w, ⟨s1, c0⟩, ⟨e, p⟩⟩ := r
  obtain ⟨a', w', ⟨s1', c0'⟩, ⟨e', p'⟩⟩ := c
  rw [DS, diagonal_mul]
  simp only [ZS, liftCtrl, dsalt]
  erw [hb s1 c0 e p s1' c0' e' p']
  unfold ifB
  by_cases hE : a = a' ∧ w = w' ∧ s1 = s1' ∧ e = e'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hE
    have key : (if c0 = c0' ∧ p = p' then (1 : ℂ) else 0) =
        if (((s1, c0), (e, p)) : (Fin K × G.C) × SaltPub G K) = ((s1, c0'), (e, p')) then 1
        else 0 := by
      by_cases h : c0 = c0' ∧ p = p'
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [if_neg h, if_neg]
        intro h2; simp only [Prod.mk.injEq] at h2; exact h ⟨h2.1.2, h2.2.2⟩
    by_cases hc : alg.ctrl k0 (a, w) = true <;> by_cases hs : e.2.1 = s1 <;>
      simp [hc, hs, Matrix.smul_apply, one_apply, Prod.mk.injEq] <;> exact key
  · rw [if_neg hE, mul_zero]
    by_cases h1 : a = a' ∧ w = w'
    · rw [if_pos h1]
      have h3 : ¬ (s1 = s1' ∧ e = e') := fun h3 => hE ⟨h1.1, h1.2, h3.1, h3.2⟩
      split_ifs with h2 h4 <;> first | rfl | (exfalso; exact h3 h4) |
        (exfalso
         have h5 : (((s1, c0), (e, p)) : (Fin K × G.C) × SaltPub G K) = ((s1', c0'), (e', p')) :=
           h4
         simp only [Prod.mk.injEq] at h5
         exact h3 ⟨h5.1.1, h5.2.1⟩)
    · rw [if_neg h1]

lemma corr_liftG (h : Ω.space.F) {t : ℕ} (cc : QCirc Ω.space (G.C × G.Pub) t) :
    Corr Ω G K hK s alg Aux h (liftG G (simAlg Ω G K s alg Aux) (cc.run h))
      (fun H => liftG (saltedFixed G K hK s) alg ((saltLiftCirc G K hK cc).run H)) := by
  unfold Corr
  intro k k' q q'
  obtain ⟨R, x⟩ := k
  obtain ⟨R', x'⟩ := k'
  obtain ⟨a, w, e, c, p⟩ := q
  obtain ⟨a', w', e', c', p'⟩ := q'
  have hb := saltLift_block (G := G) hK cc (comb Ω K s h R) t
  simp only [inB, inS, liftG, QCirc.run, simAlg]
  erw [hb s c e p s c' e' p']
  simp only [comb_self, Prod.mk.injEq]
  by_cases h1 : R = R' <;> by_cases h2 : x = x' <;> by_cases h3 : a = a' <;>
    by_cases h4 : w = w' <;> by_cases h5 : e = e' <;> simp [h1, h2, h3, h4, h5]

lemma corr_acc (h : Ω.space.F) :
    Corr Ω G K hK s alg Aux h (accProj G (simAlg Ω G K s alg Aux))
      (fun _ => accProj (saltedFixed G K hK s) alg) :=
  Corr.diag _ _ (fun _ _ => rfl)

lemma corr_rej (h : Ω.space.F) :
    Corr Ω G K hK s alg Aux h (rejProj G (simAlg Ω G K s alg Aux))
      (fun _ => rejProj (saltedFixed G K hK s) alg) :=
  Corr.diag _ _ (fun _ _ => rfl)

end Blocks

end CZ

namespace CZ

section Chain

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K) {T : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)
  (Aux : Type) [Fintype Aux] [DecidableEq Aux]

lemma corr_adv (h : Ω.space.F) (n : ℕ) :
    Corr Ω G K hK s alg Aux h (advRunTo G (simAlg Ω G K s alg Aux) h n)
      (fun H => advRunTo (saltedFixed G K hK s) alg H n) := by
  induction n with
  | zero =>
    refine Corr.congr (corr_liftA Ω G K hK s alg Aux h 0) ?_
    intro H q q'
    have h1 : DS Ω G K hK s alg 0 H = 1 := by
      unfold DS dsalt
      simp only [if_true]
      exact diagonal_one
    rw [h1, Matrix.mul_one]
    rfl
  | succ n ih =>
    have hsp1 : ∀ H, SPS Ω G K hK s alg (liftA (saltedFixed G K hK s) alg (alg.U (n + 1)) *
        DS Ω G K hK s alg (n + 1) H) := fun H =>
      sps_mul Ω G K hK s alg (sps_liftA Ω G K hK s alg _) (sps_diag Ω G K hK s alg _)
    have hsp2 : ∀ H, SPS Ω G K hK s alg (liftA (saltedFixed G K hK s) alg (alg.U (n + 1)) *
        DS Ω G K hK s alg (n + 1) H * ZS Ω G K hK s alg n H) := fun H =>
      sps_mul Ω G K hK s alg (hsp1 H) (sps_ZS Ω G K hK s alg n H)
    have h1 := ((corr_liftA Ω G K hK s alg Aux h (n + 1)).mul
      (corr_liftCtrl Ω G K hK s alg Aux h n) hsp1).mul ih hsp2
    refine Corr.congr h1 ?_
    intro H q q'
    have e1 : liftA (saltedFixed G K hK s) alg (alg.U (n + 1)) * DS Ω G K hK s alg (n + 1) H *
        ZS Ω G K hK s alg n H = liftA (saltedFixed G K hK s) alg (alg.U (n + 1)) *
          liftCtrl (saltedFixed G K hK s) alg ((saltIface G K hK).run H) (alg.ctrl n) := by
      rw [Matrix.mul_assoc, DS_ZS]
    show (liftA (saltedFixed G K hK s) alg (alg.U (n + 1)) * DS Ω G K hK s alg (n + 1) H *
        ZS Ω G K hK s alg n H * advRunTo (saltedFixed G K hK s) alg H n) _ _ = _
    rw [e1]
    rfl

lemma corr_joint (h : Ω.space.F) :
    Corr Ω G K hK s alg Aux h (jointU G (simAlg Ω G K s alg Aux) h)
      (fun H => jointU (saltedFixed G K hK s) alg H) := by
  have hsva : ∀ H, SPS Ω G K hK s alg
      (liftG (saltedFixed G K hK s) alg ((saltLiftCirc G K hK G.verify).run H) *
        advRunTo (saltedFixed G K hK s) alg H alg.t) := fun H =>
    sps_mul Ω G K hK s alg (sps_liftG_verify Ω G K hK s alg H) (sps_adv Ω G K hK s alg H _)
  exact ((corr_liftG Ω G K hK s alg Aux h G.verify).mul (corr_adv Ω G K hK s alg Aux h alg.t)
    (sps_liftG_verify Ω G K hK s alg)).mul (corr_liftG Ω G K hK s alg Aux h G.sample) hsva

lemma corr_sand (h : Ω.space.F)
    (Pr' : Matrix (Full G (simAlg Ω G K s alg Aux)) (Full G (simAlg Ω G K s alg Aux)) ℂ)
    (PrS : Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ)
    (hP : Corr Ω G K hK s alg Aux h Pr' (fun _ => PrS)) (hPS : SPS Ω G K hK s alg PrS) :
    Corr Ω G K hK s alg Aux h
      ((jointU G (simAlg Ω G K s alg Aux) h)ᴴ * Pr' * jointU G (simAlg Ω G K s alg Aux) h)
      (fun H => (jointU (saltedFixed G K hK s) alg H)ᴴ * PrS *
        jointU (saltedFixed G K hK s) alg H) := by
  have hj := corr_joint Ω G K hK s alg Aux h
  exact (hj.conjT.mul hP (fun H => sps_conjT Ω G K hK s alg (sps_joint Ω G K hK s alg H))).mul hj
    (fun H => sps_mul Ω G K hK s alg (sps_conjT Ω G K hK s alg (sps_joint Ω G K hK s alg H)) hPS)

end Chain

end CZ

namespace CZ

section Pulled

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K) {T : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)
  (Aux : Type) [Fintype Aux] [DecidableEq Aux]

lemma sumB (F : (simAlg Ω G K s alg Aux).W × (G.C × G.Pub) →
      (simAlg Ω G K s alg Aux).W × (G.C × G.Pub) → ℂ) :
    ∑ r, ∑ r', star (restInit G (simAlg Ω G K s alg Aux) r) * F r r' *
      restInit G (simAlg Ω G K s alg Aux) r' =
    ∑ cp : G.C × G.Pub, ∑ cp' : G.C × G.Pub, star (G.init cp) *
      F ((alg.w0, (s, s, Ω.space.q0)), cp) ((alg.w0, (s, s, Ω.space.q0)), cp') * G.init cp' := by
  have hj : Function.Injective (fun cp : G.C × G.Pub =>
      (((alg.w0, (s, s, Ω.space.q0)), cp) : (simAlg Ω G K s alg Aux).W × (G.C × G.Pub))) :=
    fun cp cp' hh => (Prod.mk.inj hh).2
  have hr0 : ∀ r : (simAlg Ω G K s alg Aux).W × (G.C × G.Pub),
      (∀ cp, ((((alg.w0, (s, s, Ω.space.q0)), cp) :
        (simAlg Ω G K s alg Aux).W × (G.C × G.Pub))) ≠ r) →
      restInit G (simAlg Ω G K s alg Aux) r = 0 := by
    intro r hr
    unfold restInit
    rw [if_neg]
    intro h1
    exact hr r.2 (Prod.ext h1.symm rfl)
  have hr1 : ∀ cp : G.C × G.Pub, restInit G (simAlg Ω G K s alg Aux)
      (((alg.w0, (s, s, Ω.space.q0)), cp) : (simAlg Ω G K s alg Aux).W × (G.C × G.Pub)) =
      G.init cp := by
    intro cp
    unfold restInit
    exact if_pos rfl
  refine (sum_supp _ hj _ (fun r hr => by
    apply Finset.sum_eq_zero; intro r' _; rw [hr0 r hr, star_zero, zero_mul, zero_mul])).trans ?_
  apply Finset.sum_congr rfl; intro cp _
  refine (sum_supp _ hj _ (fun r' hr' => by rw [hr0 r' hr', mul_zero])).trans ?_
  simp only [hr1]

lemma sumS (F : alg.W × ((saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub) →
      alg.W × ((saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub) → ℂ) :
    ∑ r, ∑ r', star (restInit (saltedFixed G K hK s) alg r) * F r r' *
      restInit (saltedFixed G K hK s) alg r' =
    ∑ cp : G.C × G.Pub, ∑ cp' : G.C × G.Pub, star (G.init cp) *
      F (alg.w0, ((s, cp.1), ((s, s, Ω.space.q0), cp.2)))
        (alg.w0, ((s, cp'.1), ((s, s, Ω.space.q0), cp'.2))) * G.init cp' := by
  have hj : Function.Injective (fun cp : G.C × G.Pub =>
      ((alg.w0, ((s, cp.1), ((s, s, Ω.space.q0), cp.2))) :
        alg.W × ((saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub))) := by
    intro cp cp' hh
    have h1 := congrArg (fun z : alg.W × ((Fin K × G.C) × SaltPub G K) => z.2.1.2) hh
    have h2 := congrArg (fun z : alg.W × ((Fin K × G.C) × SaltPub G K) => z.2.2.2) hh
    exact Prod.ext h1 h2
  have hr0 : ∀ r : alg.W × ((saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub),
      (∀ cp : G.C × G.Pub, ((alg.w0, ((s, cp.1), ((s, s, Ω.space.q0), cp.2))) :
        alg.W × ((saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub)) ≠ r) →
      restInit (saltedFixed G K hK s) alg r = 0 := by
    intro r hr
    obtain ⟨w, ⟨s1, c⟩, ⟨⟨e1, e2, e3⟩, p⟩⟩ := r
    unfold restInit
    by_cases hw : w = alg.w0
    · rw [if_pos hw]
      show (if s1 = s then (1 : ℂ) else 0) *
        (if e1 = s1 ∧ e2 = s1 ∧ e3 = Ω.space.q0 then 1 else 0) * G.init (c, p) = 0
      by_cases hs1 : s1 = s
      · by_cases he : e1 = s1 ∧ e2 = s1 ∧ e3 = Ω.space.q0
        · exfalso
          apply hr (c, p)
          obtain ⟨rfl, rfl, rfl⟩ := he
          subst hw
          subst hs1
          rfl
        · rw [if_neg he, mul_zero, zero_mul]
      · rw [if_neg hs1, zero_mul, zero_mul]
    · rw [if_neg hw]
  have hr1 : ∀ cp : G.C × G.Pub, restInit (saltedFixed G K hK s) alg
      ((alg.w0, ((s, cp.1), ((s, s, Ω.space.q0), cp.2))) :
        alg.W × ((saltedFixed G K hK s).C × (saltedFixed G K hK s).Pub)) = G.init cp := by
    intro cp
    unfold restInit
    rw [if_pos rfl]
    show (if s = s then (1 : ℂ) else 0) *
      (if s = s ∧ s = s ∧ Ω.space.q0 = Ω.space.q0 then 1 else 0) * G.init (cp.1, cp.2) = G.init cp
    simp
  refine (sum_supp _ hj _ (fun r hr => by
    apply Finset.sum_eq_zero; intro r' _; rw [hr0 r hr, star_zero, zero_mul, zero_mul])).trans ?_
  apply Finset.sum_congr rfl; intro cp _
  refine (sum_supp _ hj _ (fun r' hr' => by rw [hr0 r' hr', mul_zero])).trans ?_
  simp only [hr1]

lemma pulled_corr (h : Ω.space.F)
    (Pr' : Matrix (Full G (simAlg Ω G K s alg Aux)) (Full G (simAlg Ω G K s alg Aux)) ℂ)
    (PrS : Matrix (Full (saltedFixed G K hK s) alg) (Full (saltedFixed G K hK s) alg) ℂ)
    (hc : Corr Ω G K hK s alg Aux h
      ((jointU G (simAlg Ω G K s alg Aux) h)ᴴ * Pr' * jointU G (simAlg Ω G K s alg Aux) h)
      (fun H => (jointU (saltedFixed G K hK s) alg H)ᴴ * PrS *
        jointU (saltedFixed G K hK s) alg H))
    (R R' : Rs Ω K s) (x x' : Aux) (a a' : A) :
    pulledOp G (simAlg Ω G K s alg Aux) h Pr' (R, a, x) (R', a', x') =
      if (R, x) = (R', x') then
        pulledOp (saltedFixed G K hK s) alg (comb Ω K s h R) PrS a a' else 0 := by
  unfold pulledOp
  rw [sumB Ω G K s alg Aux, sumS Ω G K hK s alg]
  have hY : ∀ cp cp' : G.C × G.Pub,
      ((jointU G (simAlg Ω G K s alg Aux) h)ᴴ * Pr' * jointU G (simAlg Ω G K s alg Aux) h)
        ((R, a, x), ((alg.w0, (s, s, Ω.space.q0)), cp))
        ((R', a', x'), ((alg.w0, (s, s, Ω.space.q0)), cp')) =
      if (R, x) = (R', x') then
        ((jointU (saltedFixed G K hK s) alg (comb Ω K s h R))ᴴ * PrS *
          jointU (saltedFixed G K hK s) alg (comb Ω K s h R))
          (a, (alg.w0, ((s, cp.1), ((s, s, Ω.space.q0), cp.2))))
          (a', (alg.w0, ((s, cp'.1), ((s, s, Ω.space.q0), cp'.2)))) else 0 := fun cp cp' =>
    hc (R, x) (R', x') (a, alg.w0, (s, s, Ω.space.q0), cp.1, cp.2)
      (a', alg.w0, (s, s, Ω.space.q0), cp'.1, cp'.2)
  simp only [hY]
  by_cases hk : (R, x) = (R', x')
  · simp only [hk, if_true]
  · simp only [hk, if_false, mul_zero, zero_mul, Finset.sum_const_zero]

lemma gameOp_corr (h : Ω.space.F) (R R' : Rs Ω K s) (x x' : Aux) (a a' : A) :
    gameOp G (simAlg Ω G K s alg Aux) h (R, a, x) (R', a', x') =
      if (R, x) = (R', x') then gameOp (saltedFixed G K hK s) alg (comb Ω K s h R) a a'
      else 0 := by
  have hacc := pulled_corr Ω G K hK s alg Aux h _ _
    (corr_sand Ω G K hK s alg Aux h _ _ (corr_acc Ω G K hK s alg Aux h)
      (sps_diag Ω G K hK s alg _)) R R' x x' a a'
  have hrej := pulled_corr Ω G K hK s alg Aux h _ _
    (corr_sand Ω G K hK s alg Aux h _ _ (corr_rej Ω G K hK s alg Aux h)
      (sps_diag Ω G K hK s alg _)) R R' x x' a a'
  have hk2 : (saltedFixed G K hK s).kind = G.kind := rfl
  rcases hk : G.kind with _ | _
  · simp only [gameOp, hk2, hk]
    exact hacc
  · simp only [gameOp, hk2, hk, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hacc, hrej]
    split_ifs <;> ring

end Pulled

end CZ

namespace CZ

section Helpers

lemma projMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = ofLp (K.starProjection (toLp 2 w)) := by
  have h := ofLp_toEuclideanCLM (𝕜 := ℂ) (projMat K) (toLp 2 w)
  rw [ofLp_toLp] at h
  rw [← h]
  simp [projMat]

lemma tensorId_mulVec_apply {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z]
    (X : Matrix ι ι ℂ) (v : ι × Z → ℂ) (p : ι × Z) :
    (tensorId Z X *ᵥ v) p = (X *ᵥ fun i => v (i, p.2)) p.1 := by
  simp only [tensorId, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma sum_agree {F : Type} [Fintype F] [DecidableEq F] {K : ℕ} (s : Fin K) (H : Fin K → F)
    (g : (Fin K → F) → ℂ) :
    ∑ H', (if ∀ t, t ≠ s → H t = H' t then g H' else 0) = ∑ h, g (Function.update H s h) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun H' => H' s) (fun h => Function.update H s h)
  · intros; exact Finset.mem_univ _
  · intro h _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro t ht; rw [Function.update_of_ne ht]
  · intro H' hH'
    have hH'' : ∀ t, t ≠ s → H t = H' t := by simpa using hH'
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · rw [Function.update_of_ne ht]; exact hH'' t ht
  · intro h _; simp
  · intro H' hH'
    have hH'' : ∀ t, t ≠ s → H t = H' t := by simpa using hH'
    congr 1
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · rw [Function.update_of_ne ht]; exact (hH'' t ht).symm


lemma localOp_mulVec_apply {F : Type} [Fintype F] [DecidableEq F] {K : ℕ} (X : Matrix F F ℂ)
    (s : Fin K) (v : (Fin K → F) → ℂ) (H : Fin K → F) :
    (localOp X s *ᵥ v) H = ∑ h, X (H s) h * v (Function.update H s h) := by
  simp only [mulVec, dotProduct, localOp, ite_mul, zero_mul]
  rw [sum_agree s H (fun H' => X (H s) (H' s) * v H')]
  simp only [Function.update_self]

lemma expect_expand {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (w : ι → ℂ) :
    expect M w = ∑ a, ∑ a', star (w a) * M a a' * w a' := by
  unfold expect
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro a' _
  ring

lemma expect_purOp' {Ωs : OracleSpace} (G : Game Ωs) {T : ℕ} {A Z : Type} [Fintype A]
    [DecidableEq A] [Fintype Z] [DecidableEq Z] (alg : OnlineAlg G.Pub T A)
    (v : (Ωs.F × A) × Z → ℂ) :
    expect (tensorId Z (purOp G alg)) v =
      ∑ H, ∑ z, expect (gameOp G alg H) (fun a => v ((H, a), z)) := by
  unfold expect
  simp only [dotProduct, Pi.star_apply]
  have hm : ∀ p : (Ωs.F × A) × Z, (tensorId Z (purOp G alg) *ᵥ v) p =
      (gameOp G alg p.1.1 *ᵥ fun a => v ((p.1.1, a), p.2)) p.1.2 := by
    intro p
    rw [tensorId_mulVec_apply]
    simp only [mulVec, dotProduct, purOp, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single p.1.1]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
    · simp
  simp only [hm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro H _
  rw [Finset.sum_comm]

lemma L0_eq (Ω : BaseModel) :
    Ω.L 0 = Submodule.span ℂ {(toLp 2 (fun _ => (1 : ℂ)) : EuclideanSpace ℂ Ω.space.F)} := by
  cases Ω with
  | qrom N M hN hM =>
    show funL N M 0 = _
    unfold funL
    have hr : Set.range (fun D : {D : Fin N → Fin M // dbSize D ≤ 0} => fourierState N M D.1) =
        {fourierState N M (fun _ => ⟨0, hM⟩)} := by
      ext v
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨D, hD⟩, rfl⟩
        have hD0 : D = fun _ => ⟨0, hM⟩ := by
          funext x
          have h1 : (Finset.univ.filter fun x => (D x : ℕ) ≠ 0) = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp hD)
          have hx : x ∉ Finset.univ.filter fun x => (D x : ℕ) ≠ 0 := by rw [h1]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
          exact Fin.ext hx
        subst hD0; rfl
      · rintro rfl
        exact ⟨⟨fun _ => ⟨0, hM⟩, by simp [dbSize]⟩, rfl⟩
    rw [hr]
    have hf : fourierState N M (fun _ => ⟨0, hM⟩) = ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ) •
        (toLp 2 (fun _ => (1 : ℂ)) : EuclideanSpace ℂ (Fin N → Fin M)) := by
      ext H
      simp [fourierState, omega]
    rw [hf, Submodule.span_singleton_smul_eq]
    · rfl
    · apply isUnit_iff_ne_zero.mpr
      have : (0 : ℝ) < Real.sqrt ((M : ℝ) ^ N) :=
        Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast hM) N)
      simp [this.ne']
  | qrpm N hN =>
    show permL N 0 = _
    unfold permL
    have hr : Set.range (fun α : {α : Fin N → Option (Fin N) //
        IsPartialPerm α ∧ ppSize α ≤ 0} => vState N α.1) = {vState N (fun _ => none)} := by
      ext v
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨α, hα, hs⟩, rfl⟩
        have hα0 : α = fun _ => none := by
          funext x
          have h1 : (Finset.univ.filter fun x => (α x).isSome) = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
          have hx : x ∉ Finset.univ.filter fun x => (α x).isSome := by rw [h1]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simpa using hx
        subst hα0; rfl
      · rintro rfl
        refine ⟨⟨fun _ => none, ?_, by simp [ppSize]⟩, rfl⟩
        intro x y z hx; simp at hx
    rw [hr]
    have hf : vState N (fun _ => none) = ((Real.sqrt ((Nat.factorial N : ℕ) : ℝ))⁻¹ : ℂ) •
        (toLp 2 (fun _ => (1 : ℂ)) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
      ext H
      simp [vState, ppConsistent, ppSize]
    rw [hf, Submodule.span_singleton_smul_eq]
    · rfl
    · apply isUnit_iff_ne_zero.mpr
      have : (0 : ℝ) < Real.sqrt ((Nat.factorial N : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos N)
      simp [this.ne']

lemma projEq0_apply (Ω : BaseModel) (v : Ω.space.F → ℂ) (h : Ω.space.F) :
    (Ω.projEq 0 *ᵥ v) h = (∑ h', v h') / (Fintype.card Ω.space.F : ℂ) := by
  rw [BaseModel.projEq, projMat_mulVec]
  have hD : Ω.Dexact 0 = Ω.L 0 := by unfold BaseModel.Dexact; simp
  rw [hD, L0_eq, Submodule.starProjection_singleton]
  have hin : inner ℂ (toLp 2 (fun _ => (1 : ℂ)) : EuclideanSpace ℂ Ω.space.F) (toLp 2 v) =
      ∑ h', v h' := by
    rw [EuclideanSpace.inner_toLp_toLp]; simp [dotProduct]
  have hn : ‖(toLp 2 (fun _ => (1 : ℂ)) : EuclideanSpace ℂ Ω.space.F)‖ ^ 2 =
      (Fintype.card Ω.space.F : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp
  rw [hin, hn]
  simp

end Helpers

end CZ

namespace CZ

section Final

variable (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (s : Fin K) {T : ℕ}
  {A : Type} [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)
  (Aux : Type) [Fintype Aux] [DecidableEq Aux]

lemma expect_sim (h : Ω.space.F) (χ : Rs Ω K s × A × Aux → ℂ) :
    expect (gameOp G (simAlg Ω G K s alg Aux) h) χ =
      ∑ R, ∑ x, ∑ a, ∑ a', star (χ (R, a, x)) *
        gameOp (saltedFixed G K hK s) alg (comb Ω K s h R) a a' * χ (R, a', x) := by
  rw [expect_expand, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro R _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single R]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_eq_single x]
    · rw [gameOp_corr Ω G K hK s alg Aux]; simp
    · intro x' _ hx'
      rw [gameOp_corr Ω G K hK s alg Aux, if_neg (by simp [Ne.symm hx']), mul_zero, zero_mul]
    · simp
  · intro R' _ hR'
    apply Finset.sum_eq_zero; intro ax _
    rw [gameOp_corr Ω G K hK s alg Aux, if_neg (by simp [Ne.symm hR']), mul_zero, zero_mul]
  · simp

lemma fixed_avg (ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ)
    (hψ : tensorId Aux (tensorId A (saltProjEq Ω K s 0)) *ᵥ ψ = ψ) (H : Fin K → Ω.space.F)
    (a : A) (x : Aux) :
    ψ ((H, a), x) =
      (∑ h, ψ ((Function.update H s h, a), x)) / (Fintype.card Ω.space.F : ℂ) := by
  have h1 := congrFun hψ ((H, a), x)
  simp only [tensorId_mulVec_apply, saltProjEq, localOp_mulVec_apply] at h1
  rw [← h1]
  have h2 := projEq0_apply Ω (fun h => ψ ((Function.update H s h, a), x)) (H s)
  simp only [mulVec, dotProduct] at h2
  exact h2

lemma fixed_comb (ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ)
    (hψ : tensorId Aux (tensorId A (saltProjEq Ω K s 0)) *ᵥ ψ = ψ) (H : Fin K → Ω.space.F)
    (a : A) (x : Aux) :
    ψ ((H, a), x) =
      ψ ((comb Ω K s (Classical.arbitrary _) (fun t => H t.1), a), x) := by
  rw [fixed_avg Ω K s Aux ψ hψ H a x,
    fixed_avg Ω K s Aux ψ hψ (comb Ω K s (Classical.arbitrary _) (fun t => H t.1)) a x]
  have hu : ∀ h, Function.update H s h =
      Function.update (comb Ω K s (Classical.arbitrary _) (fun t => H t.1)) s h := by
    intro h
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · rw [Function.update_of_ne ht, Function.update_of_ne ht, comb_ne Ω K s _ _ t ht]
  simp only [hu]

lemma sum_salt (F' : (saltSpace Ω.space K hK).F → ℂ) :
    ∑ H, F' H = ∑ h, ∑ R, F' (comb Ω K s h R) := by
  refine (Fintype.sum_equiv (Equiv.funSplitAt s Ω.space.F) F'
    (fun p => F' (comb Ω K s p.1 p.2)) (fun H => by
      show F' H = F' ((Equiv.funSplitAt s Ω.space.F).symm ((Equiv.funSplitAt s Ω.space.F) H))
      rw [Equiv.symm_apply_apply])).trans ?_
  exact Fintype.sum_prod_type _

theorem part_i (halg : alg.WF) :
    ∃ alg' : OnlineAlg G.Pub T (({t : Fin K // t ≠ s} → Ω.space.F) × A × Aux), alg'.WF ∧
      ∀ ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ,
        tensorId Aux (tensorId A (saltProjEq Ω K s 0)) *ᵥ ψ = ψ →
        ∃ χ : ({t : Fin K // t ≠ s} → Ω.space.F) × A × Aux → ℂ,
          (∀ H a x, ψ ((H, a), x) = unifAmp Ω.space.F * χ (fun t => H t.1, a, x)) ∧
          expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ =
            (1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, expect (gameOp G alg' H) χ := by
  refine ⟨simAlg Ω G K s alg Aux, simAlg_WF Ω G K s alg Aux halg, ?_⟩
  intro ψ hψ
  have hcard : (0 : ℝ) < Fintype.card Ω.space.F := by exact_mod_cast Fintype.card_pos
  have hc0 : ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (Fintype.card Ω.space.F : ℝ) := Real.sqrt_pos.mpr hcard
    exact_mod_cast this.ne'
  have hcc : star ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ) = (Fintype.card Ω.space.F : ℂ) := by
    rw [show star ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ) from Complex.conj_ofReal _]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcard.le]
    simp
  refine ⟨fun r => ψ ((comb Ω K s (Classical.arbitrary _) r.1, r.2.1), r.2.2) *
    ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ), ?_, ?_⟩
  · intro H a x
    rw [fixed_comb Ω K s Aux ψ hψ H a x]
    show _ = unifAmp Ω.space.F * (ψ ((comb Ω K s (Classical.arbitrary _) (fun t => H t.1), a), x) *
      ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ))
    unfold unifAmp
    field_simp
  · have hψc : ∀ h R a x, ψ ((comb Ω K s h R, a), x) =
        ψ ((comb Ω K s (Classical.arbitrary _) R, a), x) := by
      intro h R a x
      rw [fixed_comb Ω K s Aux ψ hψ (comb Ω K s h R) a x, comb_restrict]
    refine (expect_purOp' (saltedFixed G K hK s) alg ψ).trans ?_
    simp only [expect_sim Ω G K hK s alg Aux]
    rw [sum_salt Ω K hK s, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro R _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [expect_expand, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a' _
    erw [hψc h R a x, hψc h R a' x]
    rw [star_mul']
    have key : (1 / (Fintype.card Ω.space.F : ℂ)) *
        (star ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card Ω.space.F : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [hcc]
      have : (Fintype.card Ω.space.F : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
      field_simp
    linear_combination (star (ψ ((comb Ω K s (Classical.arbitrary _) R, a), x)) *
      gameOp (saltedFixed G K hK s) alg (comb Ω K s h R) a a' *
      ψ ((comb Ω K s (Classical.arbitrary _) R, a'), x)) * key.symm

noncomputable def eqvP : (Ω.space.F × (Rs Ω K s × A × Aux)) × Unit ≃
    ((Fin K → Ω.space.F) × A) × Aux where
  toFun p := ((comb Ω K s p.1.1 p.1.2.1, p.1.2.2.1), p.1.2.2.2)
  invFun q := ((((Equiv.funSplitAt s Ω.space.F) q.1.1).1,
    ((Equiv.funSplitAt s Ω.space.F) q.1.1).2, q.1.2, q.2), ())
  left_inv p := by
    obtain ⟨⟨h, R, a, x⟩, u⟩ := p
    simp [comb]
  right_inv q := by
    obtain ⟨⟨H, a⟩, x⟩ := q
    show ((comb Ω K s ((Equiv.funSplitAt s Ω.space.F) H).1
      ((Equiv.funSplitAt s Ω.space.F) H).2, a), x) = ((H, a), x)
    rw [show comb Ω K s ((Equiv.funSplitAt s Ω.space.F) H).1
      ((Equiv.funSplitAt s Ω.space.F) H).2 = H from
      (Equiv.funSplitAt s Ω.space.F).symm_apply_apply H]

theorem part_ii (halg : alg.WF) (f : ℝ → ℝ)
    (hf : ∀ (A' : Type) [Fintype A'] [DecidableEq A'] (alg' : OnlineAlg G.Pub T A'), alg'.WF →
      ∀ (Aux' : Type) [Fintype Aux'] [DecidableEq Aux'] (φ : (Ω.space.F × A') × Aux' → ℂ),
        IsUnitVec φ →
        ‖expect (tensorId Aux' (purOp G alg')) φ‖ ≤
          f (expect (tensorId Aux' (tensorId A' Ω.Lam)) φ).re)
    (ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ) (hψ : IsUnitVec ψ) :
    ‖expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ‖ ≤
      f (expect (tensorId Aux (tensorId A (saltLam Ω K s))) ψ).re := by
  have hφu : IsUnitVec (fun p : (Ω.space.F × (Rs Ω K s × A × Aux)) × Unit =>
      ψ ((comb Ω K s p.1.1 p.1.2.1, p.1.2.2.1), p.1.2.2.2)) := by
    unfold IsUnitVec at hψ ⊢
    rw [← hψ]
    exact Equiv.sum_comp (eqvP Ω K s Aux (A := A)) (fun q => Complex.normSq (ψ q))
  have h1 := hf (Rs Ω K s × A × Aux) (simAlg Ω G K s alg Aux) (simAlg_WF Ω G K s alg Aux halg)
    Unit _ hφu
  have e1 : expect (tensorId Unit (purOp G (simAlg Ω G K s alg Aux)))
      (fun p : (Ω.space.F × (Rs Ω K s × A × Aux)) × Unit =>
        ψ ((comb Ω K s p.1.1 p.1.2.1, p.1.2.2.1), p.1.2.2.2)) =
      expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ := by
    rw [expect_purOp' G (simAlg Ω G K s alg Aux)]
    refine Eq.trans ?_ (expect_purOp' (saltedFixed G K hK s) alg ψ).symm
    rw [sum_salt Ω K hK s]
    simp only [expect_sim Ω G K hK s alg Aux, Finset.univ_unique, Finset.sum_singleton]
    apply Finset.sum_congr rfl; intro h _
    apply Finset.sum_congr rfl; intro R _
    apply Finset.sum_congr rfl; intro x _
    rw [expect_expand]
    rfl
  have e2 : expect (tensorId Unit (tensorId (Rs Ω K s × A × Aux) Ω.Lam))
      (fun p : (Ω.space.F × (Rs Ω K s × A × Aux)) × Unit =>
        ψ ((comb Ω K s p.1.1 p.1.2.1, p.1.2.2.1), p.1.2.2.2)) =
      expect (tensorId Aux (tensorId A (saltLam Ω K s))) ψ := by
    unfold expect
    simp only [dotProduct, Pi.star_apply, tensorId_mulVec_apply, saltLam, localOp_mulVec_apply]
    rw [← Equiv.sum_comp (eqvP Ω K s Aux (A := A))]
    apply Finset.sum_congr rfl; intro p _
    obtain ⟨⟨h, R, a, x⟩, u⟩ := p
    simp only [eqvP, Equiv.coe_fn_mk, comb_self, comb_update, mulVec, dotProduct]
  rw [e1, e2] at h1
  exact h1

end Final

end CZ

/-- Lemma 4.3 (arXiv:2609.37467v1, p. 21). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (K : ℕ) (hK : 0 < K)
    (s : Fin K) (T : ℕ) :
    (∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A), alg.WF →
      ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux],
      ∃ alg' : OnlineAlg G.Pub T (({t : Fin K // t ≠ s} → Ω.space.F) × A × Aux), alg'.WF ∧
        ∀ ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ,
          tensorId Aux (tensorId A (saltProjEq Ω K s 0)) *ᵥ ψ = ψ →
          ∃ χ : ({t : Fin K // t ≠ s} → Ω.space.F) × A × Aux → ℂ,
            (∀ H a x, ψ ((H, a), x) = unifAmp Ω.space.F * χ (fun t => H t.1, a, x)) ∧
            expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ =
              (1 / (Fintype.card Ω.space.F : ℂ)) * ∑ H, expect (gameOp G alg' H) χ) ∧
    (∀ f : ℝ → ℝ,
      (∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
        ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux] (φ : (Ω.space.F × A) × Aux → ℂ),
          IsUnitVec φ →
          ‖expect (tensorId Aux (purOp G alg)) φ‖ ≤
            f (expect (tensorId Aux (tensorId A Ω.Lam)) φ).re) →
      ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A), alg.WF →
        ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
          (ψ : ((Fin K → Ω.space.F) × A) × Aux → ℂ), IsUnitVec ψ →
          ‖expect (tensorId Aux (purOp (saltedFixed G K hK s) alg)) ψ‖ ≤
            f (expect (tensorId Aux (tensorId A (saltLam Ω K s))) ψ).re) := by
  refine ⟨fun A _ _ alg halg Aux _ _ => CZ.part_i Ω G K hK s alg Aux halg,
    fun f hf A _ _ alg halg Aux _ _ ψ hψ => CZ.part_ii Ω G K hK s alg Aux halg f hf ψ hψ⟩
