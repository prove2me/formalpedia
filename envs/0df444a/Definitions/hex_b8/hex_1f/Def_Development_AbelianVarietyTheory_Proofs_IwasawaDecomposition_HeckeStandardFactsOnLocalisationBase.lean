-- Prove2me | Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBase
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:20:59.364731+00:00
-- url     : https://prove2.me/theorems/b81f17ab-0933-58d0-ac6e-437d9aa6f94e
-- title:
--   Hecke Standard Facts On Localisation Base
-- statement:
--   Definitions and structural lemmas for Hecke Standard Facts On Localisation Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
namespace GlobalTheory.HeckeStdBase
end GlobalTheory.HeckeStdBase
namespace GlobalTheory.HeckeStdBase
end GlobalTheory.HeckeStdBase
namespace GlobalTheory.HeckeStdBase
end GlobalTheory.HeckeStdBase
namespace GlobalTheory.HeckeStdBase
section Gen
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
end Gen
end GlobalTheory.HeckeStdBase
namespace GlobalTheory.HeckeStdBase
theorem finite_MtL {R : Ranks} (what₂ : Rows.Data R) (μ : what₂.Tup) (j : ℕ) : Module.Finite what₂.LL (what₂.MtL μ j) := by
  have h := (what₂.jMt_basis μ j (Module.Free.chooseBasis what₂.LL _)).1
  haveI : Finite (Module.Free.ChooseBasisIndex what₂.LL (what₂.MtL μ j)) := h.finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis what₂.LL _)
variable {D : D7}
end GlobalTheory.HeckeStdBase
namespace GlobalTheory.HeckeStdBase
end GlobalTheory.HeckeStdBase


