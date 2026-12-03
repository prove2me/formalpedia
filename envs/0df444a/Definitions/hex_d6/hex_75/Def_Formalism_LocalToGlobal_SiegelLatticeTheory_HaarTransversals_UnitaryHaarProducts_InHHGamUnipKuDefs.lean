-- Prove2me | Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:50:06.070299+00:00
-- url     : https://prove2.me/theorems/d67533ce-b70d-5962-81ea-597f80f66e2c
-- title:
--   In HHGam Unip Ku Defs
-- statement:
--   Definitions and structural lemmas for In HHGam Unip Ku Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKuDefs.lean

import Mathlib
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def piG (v : VA X.B.I) : VA X.B.I :=
  v - ∑ a, hA X.B.I (X.f0 a) v • X.e0 a - ∑ a, hA X.B.I (X.e0 a) v • X.f0 a + hA X.B.I X.z0 v • X.z0
    - ∑ i, hA X.B.I (X.bwd i) v • X.bw i - ∑ i, hA X.B.I (X.bw i) v • X.bwd i
def ProjModG : Prop := ∀ v ∈ X.B.I.Lf, piG X v ∈ mL X.B.I X.B.g
def UnipCore : Prop :=
  ∀ κ : X.B.I.Gf, κ ∈ X.K2 → κ⁻¹ ∈ X.K2 →
  ∀ Y : Submodule (IntAf X.B.I.F X.B.I.E) (VA X.B.I), Y ≤ X.B.I.Lf →
    (∀ v ∈ Y, X.B.I.fmat κ *ᵥ v ∈ Y) →
    (∀ v ∈ Y, (∀ a, ZMod' X.B.I X.B.g (hA X.B.I (X.e0 a) v) ∧ ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) v)) ∧
      ZMod' X.B.I X.B.g (hA X.B.I X.z0 v)) →
    ∀ v ∈ Y, ((X.B.I.fmat κ - 1) ^ D.R.k) *ᵥ v ∈ mL X.B.I X.B.g
def CoreOfProj : Prop := ProjModG X → UnipCore X
def GlobalCondition (hK : X.LevelSubgroupCharacter) : Prop := LatOfLattice X u → UnipCore X → GamUnipKu X u hK
end Formalism.L2.SG.PoincareInHH.Cut.GU


