-- Prove2me | Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T17:48:29.481793+00:00
-- url     : https://prove2.me/theorems/f3a9977e-9861-5de8-9cf4-ba0648815862
-- title:
--   Spec Of
-- statement:
--   Definitions and structural lemmas for Spec Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
def HdgIso : Prop := ∀ (K : Type) [Field K] [CharZero K],
    ∃ e : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] [IsProper q] (a j : ℕ),
      CrystallineSemistableComparison.HT.Hdg q a (a + j) ≃ₗ[K] CrystallineSemistableComparison.Om.HodgeC q a j,
    ∀ {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ Spec (CommRingCat.of K)) [Smooth q] [IsProper q]
      [Smooth p] [IsProper p] (u : X ⟶ Y) (hu : u ≫ p = q) (a j : ℕ) (x : CrystallineSemistableComparison.HT.Hdg p a (a + j)),
      e q a j (CrystallineSemistableComparison.HT.pullH u hu a (a + j) x) = CrystallineSemistableComparison.Om.pullC u hu a j (e p a j x)
section Proj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
theorem isProper_pstr (R : Type) [CommRing R] (N : ℕ) : IsProper (PSpace.str R N) := by
  have : IsScalarTower R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0) (MvPolynomial (Fin (N + 1)) R) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0) (MvPolynomial (Fin (N + 1)) R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (spMap (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0))) := by
    apply IsClosedImmersion.spec_of_surjective
    rintro ⟨p, hp⟩
    have h0 : p.totalDegree = 0 := Nat.le_zero.1 (MvPolynomial.IsHomogeneous.totalDegree_le hp)
    exact ⟨p.coeff 0, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0).symm⟩
  unfold PSpace.str
  infer_instance
end Proj
section Mat
variable {R : Type} [Field R] {m : Type} [Fintype m] [DecidableEq m] {d : ℕ}
def invM (H : Matrix m (Fin d) R) : Matrix (Fin d) m R :=
  open Classical in
  if h : ∃ Ψ : Matrix (Fin d) m R, Ψ * H = 1 ∧ H * Ψ = 1 then h.choose else 0
end Mat
section Dict
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
example : CharZero K.1 := inferInstance
end Dict
section Build
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
theorem sm_q {M : CrystallineSemistableComparison.Model l K.1} (h : M.Sm) : IsProper M.q ∧ Smooth M.q := by
  obtain ⟨N, i, hi, hc⟩ := h.1.1
  have := isProper_pstr (CrystallineSemistableComparison.OK l K.1) N
  have hp : IsProper M.p := by rw [← hc]; infer_instance
  have hs : Smooth M.p := h.2
  exact ⟨inferInstance, inferInstance⟩
variable (K) in

abbrev IsoFam : Type 1 := ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K.1)) [Smooth q] [IsProper q] (a j : ℕ),
  CrystallineSemistableComparison.HT.Hdg q a (a + j) ≃ₗ[K.1] CrystallineSemistableComparison.Om.HodgeC q a j
def IsoNat (e : IsoFam K) : Prop := ∀ {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K.1))
  (p : Y ⟶ Spec (CommRingCat.of K.1)) [Smooth q] [IsProper q] [Smooth p] [IsProper p] (u : X ⟶ Y) (hu : u ≫ p = q)
  (a j : ℕ) (x : CrystallineSemistableComparison.HT.Hdg p a (a + j)), e q a j (CrystallineSemistableComparison.HT.pullH u hu a (a + j) x) = CrystallineSemistableComparison.Om.pullC u hu a j (e p a j x)
def eqv (e : IsoFam K) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K.1)) [Smooth q] [IsProper q] (a j m : ℕ)
    (h : a + j = m) : CrystallineSemistableComparison.HT.Hdg q a m ≃ₗ[K.1] CrystallineSemistableComparison.Om.HodgeC q a j := by
  subst h
  exact e q a j
theorem add_sub_fin {n : ℕ} (a : Fin (n + 1)) : (a : ℕ) + (n - a) = n := Nat.add_sub_cancel' (Nat.le_of_lt_succ a.2)
def hb (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ} (F : Frame (K := K) M.q n) (a : Fin (n + 1)) :
    Module.Basis (Fin (F.e a)) K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n) :=
  have := (sm_q hM).1
  have := (sm_q hM).2
  (F.c a).map (eqv e M.q a (n - a) n (add_sub_fin a)).symm
def bV {M : CrystallineSemistableComparison.Model l K.1} {n : ℕ} (F : Frame (K := K) M.q n) : Module.Basis (Fin F.d) ℚ_[l] (M.V n) := F.b
def Hm (P : CrystallineSemistableComparison.HT.HTPre l K.1) (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ}
    (F : Frame (K := K) M.q n) : Matrix F.Col (Fin F.d) ℂ_[l] :=
  fun c i => P.h M c.1 n (bV F i) ((hb e hM F c.1).coord c.2)
def Phi (P : CrystallineSemistableComparison.HT.HTPre l K.1) (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ}
    (F : Frame (K := K) M.q n) : Matrix (Fin F.d) F.Col ℂ_[l] :=
  invM (Hm P e hM F)
end Build
section Assembly
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
end Assembly
end UpperTheory.Gal.Seam.Spec


