-- Prove2me | Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:05:17.381489+00:00
-- url     : https://prove2.me/theorems/e95544e7-99cd-5047-9799-bcf4fd561235
-- title:
--   Kpp Frame W
-- statement:
--   Definitions and structural lemmas for Kpp Frame W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}
def GramW (w : HeightOneSpectrum (𝓞 I.E)) {r : ℕ} (fr frd : Fin r → Fin I.n → I.E ⊗[I.F] Af I.F) : Prop :=
  ∀ i j, hhat I (frd i) (fr j) - (if i = j then 1 else 0) ∈ Wq I w
def RepV (w : HeightOneSpectrum (𝓞 I.E)) (p : ℕ) {r : ℕ} (u : Fin r → Fin I.n → I.E ⊗[I.F] Af I.F)
    (v : Fin I.n → I.E ⊗[I.F] Af I.F) (a : Fin r → ZMod p) : Prop :=
  v - ∑ j, (((a j).val : ℕ) : I.E ⊗[I.F] Af I.F) • u j ∈ Lq I w
end Formalism.L2.SG.Pf.KppFrameW


