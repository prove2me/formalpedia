-- Prove2me | Definitions.hex_4c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDisjointUnipotentCellsCoverCompactMiraboli
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDisjointUnipotentCellsCoverCompactMiraboli
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T02:14:30.351527+00:00
-- url     : https://prove2.me/theorems/4c142da1-5254-50ff-a25d-acb0e57ba6d6
-- title:
--   Exists Disjoint Unipotent Cells Cover Compact Miraboli
-- statement:
--   Definitions and structural lemmas for Exists Disjoint Unipotent Cells Cover Compact Miraboli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDisjointUnipotentCellsCoverCompactMiraboli.lean

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_10.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSubgroupSubsetNhdsOne
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
namespace GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
section UT
variable {R R' : Type} [CommRing R] [CommRing R'] {a : ℕ}
def IsUT (M : Matrix (Fin a) (Fin a) R) : Prop :=
  (∀ i j : Fin a, j < i → M i j = 0) ∧ ∀ i, M i i = 1
theorem IsUT.map {M : Matrix (Fin a) (Fin a) R} (hM : IsUT M) (f : R →+* R') : IsUT (M.map f) :=
  ⟨fun i j h => by rw [Matrix.map_apply, hM.1 i j h, map_zero], fun i => by rw [Matrix.map_apply, hM.2 i, map_one]⟩
end UT
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.JSW.MirPatch.Cover
namespace GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable (E) in

def Zset (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) : Set (GA E (m + 1)) :=
  {c | (∀ j, (c : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad E)) (Fin.last m) j = if j = Fin.last m then 1 else 0) ∧
    ∀ w ∉ S, IsUT ((GeneralLinearGroup.map ((pLoc E w).comp (pFin E)) c : GL (Fin (m + 1)) (w.adicCompletion E)) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) (w.adicCompletion E))}
end GlobalTheory.JSW.MirPatch.Cover
namespace GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
end GlobalTheory.JSW.MirPatch.Cover


