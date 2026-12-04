-- Prove2me | Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:58:18.357248+00:00
-- url     : https://prove2.me/theorems/076f97bf-845f-5814-b5be-fdb5c94dc9e2
-- title:
--   Induced Vanish Of Vanish On Integral
-- statement:
--   Definitions and structural lemmas for Induced Vanish Of Vanish On Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
namespace PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}
abbrev stdE (a a' : ℕ) : Fin a ⊕ Fin a' ≃ Fin (a + a') := stdSum (rfl : a + a' = a + a')
abbrev rhoD (a a' : ℕ) (α β : kˣ →* ℂˣ) : Representation ℂ (Levi k (Two (Fin a) (Fin a'))) (ℂ ⊗[ℂ] ℂ) :=
  (extTensor (detRep (Fin a) α) (detRep (Fin a') β)).comp (leviTwo k (Fin a) (Fin a')).symm.toMonoidHom
def toFn (a a' : ℕ) (α β : kˣ →* ℂˣ) : IndSp (two (stdE a a')) (rhoD a a' α β) →ₗ[ℂ] (GL (Fin (a + a')) k → ℂ) where
  toFun f := fun g => TensorProduct.lid ℂ ℂ (f.1.1 g)
  map_add' f f' := funext fun g => map_add (TensorProduct.lid ℂ ℂ) (f.1.1 g) (f'.1.1 g)
  map_smul' c f := funext fun g => map_smul (TensorProduct.lid ℂ ℂ) c (f.1.1 g)
end PositivityTheory.ThK.SplitLoc
namespace PositivityTheory.ThK.SplitDict
open PositivityTheory.ThK.SplitLoc GlobalTheory.SplitWeil GlobalTheory.SmGL
end PositivityTheory.ThK.SplitDict


