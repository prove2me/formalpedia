-- Prove2me | Definitions.hex_cc.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PreimageMono
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PreimageMono
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:00:24.910881+00:00
-- url     : https://prove2.me/theorems/ccc2fb61-8d77-55f8-a329-6cb2309a416a
-- title:
--   Preimage Mono
-- statement:
--   Definitions and structural lemmas for Preimage Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PreimageMono.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
import Definitions.hex_23.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCechCohomologyFinite
import Definitions.hex_51.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverCupActionBasis
import Definitions.hex_15.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishing
import Definitions.hex_34.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherian
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_90.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobSerre
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Theorems.hex_f2.hex_d1.Thm_CrystallineSemistableComparison_B_P_fib
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_CompanionTheory_ChartAlg_eq_specMap
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_specMap
import Theorems.hex_d1.hex_68.Thm_GlobalTheory_CompanionTheory_ChartAlg_fromSpec_comp
import Theorems.hex_fd.hex_7a.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_fromSpec
import Theorems.hex_aa.hex_b4.Thm_GlobalTheory_CompanionTheory_FibGr_fib_fst
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.ChartAlg (fromSpec_comp top_le_fromSpec eq_specMap evalAt_specMap)
section Chart
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {γ : DividedPowers I} {p : ℕ}
theorem inY_of_inU {V : X.Opens} {T : Thick (nlFun γ p X q κ)} (h : InU V T) :
    InY (fib hI q κ γ p) (jF hI q κ ⁻¹ᵁ V) T := by
  have e := fib_fst (γ := γ) (p := p) hI T
  unfold InU at h
  rw [← e] at h
  exact h
abbrev jf (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) (V : X.Opens) : Γ(X, V) →+* Γ(XF hI q κ, jF hI q κ ⁻¹ᵁ V) :=
  ((jF hI q κ).app V).hom
end Chart
section Geo
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) (γ : DividedPowers I) (p : ℕ)
abbrev SQ (W : X.Opens) : ObjectProperty (Thick (nlFun γ p X q κ)) := St ⊤ {W}
variable {q κ γ p}
theorem preimage_mono' {V W : X.Opens} (h : W ≤ V) : jF hI q κ ⁻¹ᵁ W ≤ jF hI q κ ⁻¹ᵁ V := fun _ hx => h hx
end Geo
section Vb
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {γ : DividedPowers I} {p : ℕ}
end Vb
section Fin
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {γ : DividedPowers I} {p : ℕ}
end Fin
end GlobalTheory.CompanionTheory.FibGr
end


