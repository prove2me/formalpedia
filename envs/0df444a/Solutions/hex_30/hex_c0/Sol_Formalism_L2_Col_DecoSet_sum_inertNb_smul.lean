-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.sum_inertNb_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:32:36.779846+00:00
-- url     : https://prove2.me/submissions/fa0ff6b0-cd73-4ebe-874f-fc7451f9c7bd

import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_d2.hex_fc.Def_Formalism_LocalToGlobal_Columns_UnipotentRightActionFunctionsW
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution {M : Type} [AddCommMonoid M] (P : Ideal (𝓞 E)) (s : List ℕ)
    (g : UF E n × GLG E n SG) (d : DecoSet E n ST SG) (ψ : DecoSet E n ST SG → M) :
    ∑ e ∈ (g • d).inertNb P s, ψ e = ∑ e ∈ d.inertNb P s, ψ (g • e) := by
  symm
  exact Finset.sum_equiv (MulAction.toPerm g) (fun e => (DecoSet.smul_mem_inertNb_iff g).symm) (fun e _ => rfl)
end DecoSet
end Formalism.L2.Col
