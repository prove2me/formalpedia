-- Prove2me | Definitions.hex_01.hex_28.Def_Development_AutomorphicArithmetic_DivisorFrames_ArithmeticFunctionInducedBound
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ArithmeticFunctionInducedBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T06:54:24.577499+00:00
-- url     : https://prove2.me/theorems/0128970f-d4eb-5716-808d-945935fe0851
-- title:
--   Arithmetic Function Induced Bound
-- statement:
--   Definitions and structural lemmas for Arithmetic Function Induced Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArithmeticFunctionInducedBound.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Theorems.hex_75.hex_38.Thm_GlobalTheory_CoverNorm_Isom_j_gen_specializes
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
namespace UpperTheory.VertGlob
open GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.ArInt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrivFlag GlobalTheory.CoverNorm.Isom GlobalTheory.CompHt GlobalTheory.AllWt
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def CReads (V : Mean4O.Cover Y) (L : LB V.X) (s : L.ι → V.X.functionFieldˣ) (f : Y.X → Y.Fn)
    (l : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (e : TrueGeo.Ext v) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ V.G)
    (yt : Sp e.O ⟶ V.X) (i : L.ι), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j → ⊤ ≤ yt ⁻¹ᵁ L.U i →
    UnitAt (below z) (V.φ (f (below y.1)) * SmallSec.fnMap V.j (j_gen_specializes V) (s i)) ∧
      l v e y = Real.log (e.w (TrueGeo.valAt z
        (V.φ (f (below y.1)) * SmallSec.fnMap V.j (j_gen_specializes V) (s i))))
end UpperTheory.VertGlob


