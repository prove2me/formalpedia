-- Prove2me | Definitions.hex_31.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_VecMulScCInr
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_VecMulScCInr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:45:21.286538+00:00
-- url     : https://prove2.me/theorems/31d7e38b-32d7-5076-8011-fb9d2c388f2b
-- title:
--   Vec Mul Sc CInr
-- statement:
--   Definitions and structural lemmas for Vec Mul Sc CInr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/VecMulScCInr.lean

import Definitions.hex_00.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_FGInvariant
import Theorems.hex_9e.hex_27.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scC_mem
import Theorems.hex_9c.hex_55.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scC_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
section ScaleA4
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) (qi : E) {r : ℕ}
structure ScHyp (O : Subring E) (cj : E →+* E) (qi T T' α : E) : Prop where
  cjcj : ∀ x, cj (cj x) = x
  cjO : ∀ x ∈ O, cj x ∈ O
  qic : cj qi = qi
  Tc : cj T = T
  T'c : cj T' = T'
  αO : α ∈ O
  αn : α * cj α = 1
  βO : (α - 1) * qi ∈ O
variable {O cj qi} {T T' α : E}
theorem ScHyp.cα_mem (h : ScHyp O cj qi T T' α) : cj α ∈ O := h.cjO α h.αO
theorem ScHyp.β'_mem (h : ScHyp O cj qi T T' α) : -((α - 1) * qi * cj α) ∈ O :=
  O.neg_mem (O.mul_mem h.βO h.cα_mem)
theorem ScHyp.C_mul (h : ScHyp O cj qi T T' α) :
    scC r α ((α - 1) * qi) * scC r (cj α) (-((α - 1) * qi * cj α)) = 1 :=
  scC_mul_inv α _ (cj α) _ h.αn rfl
theorem ScHyp.C'_mul (h : ScHyp O cj qi T T' α) :
    scC r (cj α) (-((α - 1) * qi * cj α)) * scC r α ((α - 1) * qi) = 1 := by
  have hc : cj α * α = 1 := by rw [mul_comm]; exact h.αn
  exact scC_mul_inv (cj α) _ α _ hc (by linear_combination (-((α - 1) * qi)) * hc)
def scA (h : ScHyp O cj qi T T' α) : Matrix (Ix r) (Ix r) O :=
  toOm O ((scC r α ((α - 1) * qi)).map cj) fun i j => h.cjO _ (scC_mem O α _ h.αO h.βO i j)
def scA' (h : ScHyp O cj qi T T' α) : Matrix (Ix r) (Ix r) O :=
  toOm O ((scC r (cj α) (-((α - 1) * qi * cj α))).map cj) fun i j =>
    h.cjO _ (scC_mem O _ _ h.cα_mem h.β'_mem i j)
theorem scA_mul (h : ScHyp O cj qi T T' α) : scA (r := r) h * scA' h = 1 := by
  refine Matrix.map_injective (f := O.subtype) Subtype.val_injective ?_
  show (scA h * scA' h).map O.subtype = (1 : Matrix (Ix r) (Ix r) O).map O.subtype
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : (scA (r := r) h).map O.subtype = (scC r α ((α - 1) * qi)).map cj := by
    ext i j
    rfl
  have e2 : (scA' (r := r) h).map O.subtype = (scC r (cj α) (-((α - 1) * qi * cj α))).map cj := by
    ext i j
    rfl
  rw [e1, e2, ← Matrix.map_mul, h.C_mul, Matrix.map_one _ (map_zero cj) (map_one cj)]
theorem scA'_mul (h : ScHyp O cj qi T T' α) : scA' (r := r) h * scA h = 1 := by
  refine Matrix.map_injective (f := O.subtype) Subtype.val_injective ?_
  show (scA' h * scA h).map O.subtype = (1 : Matrix (Ix r) (Ix r) O).map O.subtype
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : (scA (r := r) h).map O.subtype = (scC r α ((α - 1) * qi)).map cj := by
    ext i j
    rfl
  have e2 : (scA' (r := r) h).map O.subtype = (scC r (cj α) (-((α - 1) * qi * cj α))).map cj := by
    ext i j
    rfl
  rw [e1, e2, ← Matrix.map_mul, h.C'_mul, Matrix.map_one _ (map_zero cj) (map_one cj)]
def scPhi (h : ScHyp O cj qi T T' α) : (Ix r → O) ≃ₗ[O] (Ix r → O) :=
  phiEq O (scA h) (scA' h) (scA_mul h) (scA'_mul h)
end ScaleA4
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork


