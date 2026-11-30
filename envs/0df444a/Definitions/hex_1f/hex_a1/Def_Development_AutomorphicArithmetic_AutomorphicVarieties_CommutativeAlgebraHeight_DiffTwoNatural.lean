-- Prove2me | Definitions.hex_1f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DiffTwoNatural
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DiffTwoNatural
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:06.394505+00:00
-- url     : https://prove2.me/theorems/1fa18e84-582f-5376-af0a-8bffb2303ff4
-- title:
--   Diff Two Natural
-- statement:
--   Definitions and structural lemmas for Diff Two Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DiffTwoNatural.lean

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_84.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UPoly
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
noncomputable section
variable {n : ℕ} {A A' G : Type} [CommRing A] [CommRing A'] [Group G] [Fintype G] [DecidableEq G]
def PRep (D : GDet n A G) (P : MvPolynomial G A) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra A S] (y : MonoidAlgebra S G),
    D.D S y = MvPolynomial.aeval (fun g => y.coeff g) P
def el {S : Type} [CommRing S] (c : G → S) : MonoidAlgebra S G := ∑ g, MonoidAlgebra.single g (c g)
theorem el_coeff {S : Type} [CommRing S] (c : G → S) (g : G) : (el c).coeff g = c g := by
  simp [el, Finsupp.single_apply]
theorem PRep.el {D : GDet n A G} {P : MvPolynomial G A} (h : PRep D P) {S : Type} [CommRing S] [Algebra A S]
    (c : G → S) : D.D S (el c) = MvPolynomial.aeval c P := by
  rw [h]
  simp only [el_coeff]
omit [Fintype G] [DecidableEq G] in
theorem PRep.map {D : GDet n A G} {P : MvPolynomial G A} (h : PRep D P) (f : A →+* A') :
    PRep (D.map f) (MvPolynomial.map f P) := by
  intro S _ _ y
  letI : Algebra A S := ((algebraMap A' S).comp f).toAlgebra
  show D.D S y = _
  rw [h S y, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rfl
def d1 (P : MvPolynomial G A) : A := MvPolynomial.eval (Pi.single 1 1) P - 1
def d2 (P : MvPolynomial G A) : MvPolynomial (G ⊕ G) A :=
  MvPolynomial.aeval (fun g : G => ∑ a : G, (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr (a⁻¹ * g)) :
    MvPolynomial (G ⊕ G) A)) P - MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr P
theorem PRep.d1 {D : GDet n A G} {P : MvPolynomial G A} (h : PRep D P) : d1 P = 0 := by
  have h1 : _root_.el (Pi.single (1 : G) (1 : A)) = 1 := by
    rw [MonoidAlgebra.one_def]
    apply MonoidAlgebra.ext
    ext g
    rw [el_coeff, MonoidAlgebra.coeff_single]
    by_cases hg : g = 1 <;> simp [hg]
  have := h.el (S := A) (Pi.single 1 1)
  rw [h1, map_one] at this
  unfold _root_.d1
  rw [sub_eq_zero]
  simpa [MvPolynomial.coe_aeval_eq_eval] using this.symm
theorem PRep.d2 {D : GDet n A G} {P : MvPolynomial G A} (h : PRep D P) : d2 P = 0 := by
  have hx := h.el (S := MvPolynomial (G ⊕ G) A) (fun a => MvPolynomial.X (Sum.inl a))
  have hy := h.el (S := MvPolynomial (G ⊕ G) A) (fun a => MvPolynomial.X (Sum.inr a))
  have hxy := h (MvPolynomial (G ⊕ G) A)
    (_root_.el (fun a : G => (MvPolynomial.X (Sum.inl a) : MvPolynomial (G ⊕ G) A)) *
      _root_.el (fun a : G => (MvPolynomial.X (Sum.inr a) : MvPolynomial (G ⊕ G) A)))
  rw [map_mul, hx, hy] at hxy
  have hc : (fun g => (_root_.el (fun a : G => (MvPolynomial.X (Sum.inl a) : MvPolynomial (G ⊕ G) A)) *
      _root_.el (fun a : G => (MvPolynomial.X (Sum.inr a) : MvPolynomial (G ⊕ G) A))).coeff g) =
      fun g => ∑ a : G, (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr (a⁻¹ * g)) :
        MvPolynomial (G ⊕ G) A) := by
    funext g
    simp only [_root_.el, Finset.sum_mul_sum, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
      MonoidAlgebra.coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (a⁻¹ * g)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hab
      exact hb (eq_inv_mul_of_mul_eq hab)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [hc] at hxy
  have e1 : MvPolynomial.rename Sum.inl P =
      MvPolynomial.aeval (fun a => (MvPolynomial.X (Sum.inl a) : MvPolynomial (G ⊕ G) A)) P := by
    rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename Sum.inl P), MvPolynomial.aeval_rename]
    rfl
  have e2 : MvPolynomial.rename Sum.inr P =
      MvPolynomial.aeval (fun a => (MvPolynomial.X (Sum.inr a) : MvPolynomial (G ⊕ G) A)) P := by
    rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename Sum.inr P), MvPolynomial.aeval_rename]
    rfl
  unfold _root_.d2
  rw [sub_eq_zero, ← hxy, e1, e2]
def Mn (G : Type) (n : ℕ) : Type := {d : G →₀ ℕ // d.degree = n}
instance (G : Type) [Finite G] (n : ℕ) : Finite (Mn G n) :=
  ((Finsupp.finite_of_degree_le (σ := G) n).subset fun _ h => le_of_eq h).to_subtype
def pol (a : Mn G n → A) : MvPolynomial G A :=
  letI := Fintype.ofFinite (Mn G n)
  ∑ s, MvPolynomial.monomial s.1 (a s)
def defI (P : MvPolynomial G A) : Ideal A :=
  Ideal.span (insert (d1 P) (Set.range fun d => MvPolynomial.coeff d (d2 P)))
end


