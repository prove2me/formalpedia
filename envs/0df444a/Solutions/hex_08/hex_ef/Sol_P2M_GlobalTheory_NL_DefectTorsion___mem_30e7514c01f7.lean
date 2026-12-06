-- Prove2me | solution 1 for P2M_GlobalTheory_NL_DefectTorsion___mem_30e7514c01f7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:55:59.348721+00:00
-- url     : https://prove2.me/submissions/fe92b2bb-5a59-497a-b71a-ad1c01bce3d1

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fKsOntoUpToPow
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumpsStatement
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefectTorsionSecondCohomologyKernel
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.DefectTorsion
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
private theorem sum_letE_eq_one' [NeZero n] : ∑ j : ZMod n, (letE j : LetA O n) = 1 := by
  funext i
  simp [letE, Finset.sum_apply, Pi.single_apply]
end Generic
end GlobalTheory.NL.DefectTorsion
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.DefectTorsion
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
theorem solution [NeZero n] (T : LocLat G Qp LL O) (M h : ZMod n → ℕ) (h5 : p5 W T M h) (x : W.DD T)
    (hx : x ∈ W.N T) : W.Q ^ mx M • W.φD T x ∈ W.N T := by
  have hx' : x = ∑ j, (letE j : LetA O n) • x := by
    rw [← Finset.sum_smul, sum_letE_eq_one', one_smul]
  rw [hx', map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  have hj : (letE j : LetA O n) • x ∈ W.Nl T (j + 1 - 1) := by
    rw [add_sub_cancel_right]
    show (letE j : LetA O n) • x ∈ Submodule.map ((letE j : LetA O n) • LinearMap.id) (W.N T)
    exact Submodule.mem_map_of_mem hx
  have hle : M (j + 1) ≤ mx M := le_ciSup (Finite.bddAbove_range M) (j + 1)
  have h1 := h5.1 (j + 1) _ hj
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ h1
