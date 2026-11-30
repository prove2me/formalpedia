-- Prove2me | Definitions.hex_b1.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MultidegreePartFinitelyGenerated
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_MultidegreePartFinitelyGenerated
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:42.908492+00:00
-- url     : https://prove2.me/theorems/b18e5612-3886-57cd-8385-85f8f073b7b2
-- title:
--   Multidegree Part Finitely Generated
-- statement:
--   Definitions and structural lemmas for Multidegree Part Finitely Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MultidegreePartFinitelyGenerated.lean

import Definitions.hex_55.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerMonomialExpansion
import Theorems.hex_91.hex_f7.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_add_mem
import Theorems.hex_1a.hex_56.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_smul_mem
import Theorems.hex_14.hex_51.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_zero_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def fockLattice {p : ℕ} (hV : ValuationProperties p O) (σ : Type) : Submodule O (MvPolynomial σ (KK O)) where
  carrier := {F | InBB (O := O) p F}
  zero_mem' := fock_lattice_zero_mem hV
  add_mem' := fun hF hG => fock_lattice_add_mem hV hF hG
  smul_mem' := fun o _ hF => fock_lattice_smul_mem hV o hF
end Formalism.MainNotions.G.GLWeightTheory


