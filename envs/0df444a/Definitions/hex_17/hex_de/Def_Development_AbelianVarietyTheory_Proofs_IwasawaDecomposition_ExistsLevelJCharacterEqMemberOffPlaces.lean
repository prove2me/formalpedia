-- Prove2me | Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:16:19.791701+00:00
-- url     : https://prove2.me/theorems/17de824d-a75f-546f-93b5-1eb0f19f60b0
-- title:
--   Exists Level JCharacter Eq Member Off Places
-- statement:
--   Definitions and structural lemmas for Exists Level JCharacter Eq Member Off Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_5e.hex_9a.Thm_Formalism_UG_P_afsplitU_mul
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
open Formalism.UG.P
section Cut
variable {F : Type} {iF : Field F} [NumberField F] {E : Type} {iE : Field E} [NumberField E]
  {iA : Algebra F E} {n : Type} [Fintype n] [DecidableEq n]
def cut1 (v : HeightOneSpectrum (𝓞 F)) :
    GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) →* GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) where
  toFun x := afsplitU v 1 x
  map_one' := by
    apply Units.ext
    rw [afsplitU_coe, Units.val_one, Units.val_one, afsplitC_one]
  map_mul' x y := by
    rw [← afsplitU_mul, one_mul]
def cutL (l : List (HeightOneSpectrum (𝓞 F))) :
    GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) →* GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F) :=
  l.foldr (fun v f => (cut1 v).comp f) (MonoidHom.id _)
end Cut
section Re
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Re
end GlobalTheory.Mem.Col2.TC.ChiOffQ
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
end GlobalTheory.Mem.Col2.TC.ChiOffQ
namespace GlobalTheory.Mem.Col2.TC
end GlobalTheory.Mem.Col2.TC


