-- Prove2me | Definitions.hex_32.hex_92.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CardResOK
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CardResOK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:58:33.413689+00:00
-- url     : https://prove2.me/theorems/32920eba-2def-5625-ba99-fcd1b26aa5bb
-- title:
--   Card Res OK
-- statement:
--   Definitions and structural lemmas for Card Res OK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/CardResOK.lean

import Definitions.hex_cf.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrysCopy
import Definitions.hex_bb.hex_0a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FlatOfDvr
import Definitions.hex_2a.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_BcCover
import Definitions.hex_a5.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_IntMap
import Definitions.hex_41.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_OkDvr
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_f4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FKEqResDeg
import Theorems.hex_e8.hex_55.Thm_CrystallineSemistableComparison_OK_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.Pst TensorProduct Module Matrix CrystallineSemistableComparison
open GlobalTheory.GalV (HTower)
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo UpperTheory.Gal.Seam
theorem mem_OK_iff {l : ℕ} [Fact l.Prime] (K : FinExt l) (x : ↥K.1) : x ∈ OK l K.1 ↔ x ∈ OL K := by
  rw [OK_eq]; rfl
def okEquiv {l : ℕ} [Fact l.Prime] (K : FinExt l) : ↥(OL K) ≃+* ↥(OK l K.1) where
  toFun b := ⟨b.1, (mem_OK_iff K b.1).2 b.2⟩
  invFun c := ⟨c.1, (mem_OK_iff K c.1).1 c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
end UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo UpperTheory.Gal.Seam UpperTheory.Ru.crystallineComparison


