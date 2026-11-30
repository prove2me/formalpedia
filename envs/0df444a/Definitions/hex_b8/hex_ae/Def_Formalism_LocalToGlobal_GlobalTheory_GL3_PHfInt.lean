-- Prove2me | Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:21:23.66005+00:00
-- url     : https://prove2.me/theorems/b8aec8ec-1de3-5dc3-89e6-8bdb98533fee
-- title:
--   PHf Int
-- statement:
--   Definitions and structural lemmas for PHf Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfInt.lean

import Mathlib
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
import Definitions.hex_af.hex_92.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrdUnimod
import Definitions.hex_e3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonicAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
open Polynomial NumberField Matrix
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Matrix
variable (D : D7)
def sE {N N' : ℕ} (A B : Matrix (Fin N') (Fin N) D.host.E) : D.host.E :=
  ∑ i, ∑ j, A i j * D.host.conj (B i j)
theorem conj_int (o : 𝓞 D.host.E) : IsIntegral ℤ (D.host.conj (o : D.host.E)) :=
  o.isIntegral_coe.map (D.host.conj : D.host.E →ₐ[ℚ] D.host.E).toRingHom.toIntAlgHom
def cO (o : 𝓞 D.host.E) : 𝓞 D.host.E := ⟨D.host.conj (o : D.host.E), conj_int D o⟩
def TrOK (z : D.host.E) : Prop :=
  ∀ o : 𝓞 D.host.E, IsIntegral ℤ (Algebra.trace D.host.K D.host.E ((o : D.host.E) * z))
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
end


