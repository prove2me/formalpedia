-- Prove2me | Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:23:49.50881+00:00
-- url     : https://prove2.me/theorems/a80ae21e-abc9-50c4-9d2a-71c54534e1f9
-- title:
--   Valued Lt Of Mem
-- statement:
--   Definitions and structural lemmas for Valued Lt Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLtOfMem.lean

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
def idem (F : Type) [Field F] [NumberField F] [Algebra F E] (P : HeightOneSpectrum (𝓞 E)) : AfE F E :=
  (finAf F E (localIdele E P (atFin P (Units.mk0 2 two_ne_zero))) : AfE F E) - 1
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
variable (Q : Finset (HeightOneSpectrum (𝓞 E)))
def glue (z : AfE F E) (a b : HeightOneSpectrum (𝓞 E) → E) : AfE F E :=
  (1 - ∑ P ∈ Q, idem F P - σ (∑ P ∈ Q, idem F P)) * z + ∑ P ∈ Q, idem F P * ι (a P) + σ (∑ P ∈ Q, idem F P * ι (b P))
variable {hc Q} {n : ℕ}
def mat (f : Sp E n ≃ₗ[E] Sp E n) : Matrix (Fin n) (Fin n) E := Matrix.of fun i j => f (Pi.single j 1) i
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Mem.Col2.PtExist


