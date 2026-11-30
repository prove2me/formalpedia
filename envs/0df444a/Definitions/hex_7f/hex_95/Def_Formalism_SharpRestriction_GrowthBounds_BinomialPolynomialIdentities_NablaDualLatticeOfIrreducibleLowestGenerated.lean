-- Prove2me | Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:15:52.053088+00:00
-- url     : https://prove2.me/theorems/7f95cc2b-40ee-5dda-aada-3b603bf63414
-- title:
--   Nabla Dual Lattice Of Irreducible Lowest Generated
-- statement:
--   Definitions and structural lemmas for Nabla Dual Lattice Of Irreducible Lowest Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
section
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
def NSub (E : GLOps n (KK O) V) (x0 : V) : Submodule O (Module.Dual (KK O) V) where
  carrier := {ψ | ∀ u' ∈ UZmon (dualOps E), Oval O (u' ψ x0)}
  zero_mem' := fun u' _ => by rw [map_zero]; exact Oval.zero
  add_mem' := fun {a b} ha hb u' hu => by
    rw [map_add, LinearMap.add_apply]; exact (ha u' hu).add (hb u' hu)
  smul_mem' := fun c ψ hψ u' hu => by
    rw [← algebraMap_smul (KK O) c ψ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Oval.mul ⟨c, rfl⟩ (hψ u' hu)
end
end Formalism.MainNotions.G.ColumnFamilies


