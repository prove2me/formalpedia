-- Prove2me | Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
-- name    : GroundTheory_PAdicHodge_SenTateCharTower
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:14.186005+00:00
-- url     : https://prove2.me/theorems/83465053-7688-5c5c-acd8-4a0589fd1aac
-- title:
--   Sen Tate Char Tower
-- statement:
--   Definitions and structural lemmas for Sen Tate Char Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
instance isAlgClosure_padicAlgCl : IsAlgClosure K (PadicAlgCl p) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K⟩
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
def charTowerGal (k : ℕ) : Subgroup Gal(PadicAlgCl p/K) := (unitsOneAdd p k).comap η
instance charTowerGal_normal (k : ℕ) : (charTowerGal η k).Normal :=
  Subgroup.Normal.comap (Subgroup.normal_of_isMulCommutative _) η
variable {η}
variable (η)
def charTower (k : ℕ) : IntermediateField K (PadicAlgCl p) :=
  _root_.IntermediateField.fixedField (charTowerGal η k)
variable {η}
section CFT
variable (K) [FiniteDimensional ℚ_[p] K]
def artinGal (n : ℕ) : Subgroup Gal(PadicAlgCl p/K) :=
  ((unitFiltrationUnits K n).map (localArtinMap K (PadicAlgCl p))).comap
    (AlgEquiv.restrictNormalHom (maximalAbelianExtension K (PadicAlgCl p)))
variable (η) in

def artinImage (n : ℕ) : Subgroup ℤ_[p]ˣ := (artinGal K n).map η
variable {K}
end CFT
end SenTateChar
end GroundTheory.PAdicHodge


