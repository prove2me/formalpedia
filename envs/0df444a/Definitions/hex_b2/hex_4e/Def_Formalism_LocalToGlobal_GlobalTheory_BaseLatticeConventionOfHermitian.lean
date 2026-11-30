-- Prove2me | Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
-- name    : Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:08:39.26417+00:00
-- url     : https://prove2.me/theorems/b24e7d17-fdb9-51eb-9cba-798e8289a74c
-- title:
--   Base Lattice Convention Of Hermitian
-- statement:
--   Definitions and structural lemmas for Base Lattice Convention Of Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
variable {hc : CMData F E} {S : HSpace E}
end Gen
end Formalism.L2.GlobalTheoryTheory.Comp
namespace Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def conjInt (D : D7) (x : 𝓞 D.host.E) : 𝓞 D.host.E :=
  ⟨D.host.conj (x : D.host.E), (RingOfIntegers.isIntegral_coe x).map (D.host.conj.toAlgHom.restrictScalars ℤ)⟩
end Formalism.L2.GlobalTheoryTheory
end


