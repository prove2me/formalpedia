-- Prove2me | Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:15:10.464564+00:00
-- url     : https://prove2.me/theorems/3ed34cea-5f56-5a48-8849-6cad14ef900c
-- title:
--   Loc Sp Bot
-- statement:
--   Definitions and structural lemmas for Loc Sp Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/LocSpBot.lean

import Mathlib
import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG
open scoped TensorProduct
def locSp {E : Type} [Field E] [NumberField E] (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (ρ : E →+* K) {N : ℕ}
    (L : Submodule (𝓞 E) (Fin N → E)) : Submodule R (Fin N → K) :=
  Submodule.span R ((fun (x : Fin N → E) k => ρ (x k)) '' (L : Set (Fin N → E)))
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n p : ℕ} {G : GAtP p}
def SplAlg (A : LocAt F E n G) : Prop :=
  ∀ v (x : (A.pl v).1.adicCompletion F), A.spl v ((1 : E) ⊗ₜ[F] x) = (x, x)
def LbAtB (A : LocAt F E n G) (Lb : Submodule (𝓞 E) (Fin n → E)) : Prop :=
  ∀ v : Fin G.P.nV, locSp (G.P.W v) (A.iw v) Lb =
    colSpan (G.P.W v) ((bc (A.iw v) A.B : GL (Fin n) (G.P.Qq v)) : Matrix (Fin n) (Fin n) (G.P.Qq v))
def facQ (A : LocAt F E n G) (v : Fin G.P.nV) (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : GL (Fin n) (G.P.Qq v) :=
  bc ((A.eQ v).symm : (A.pl v).1.adicCompletion F →+* G.P.Qq v) (bc (A.ph v) (bc (prV (E := E) (A.pl v).1) y))
def LatAdLoc (A : LocAt F E n G) (Lb : Submodule (𝓞 E) (Fin n → E)) : Prop :=
  ∀ (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (v : Fin G.P.nV),
    locSp (G.P.W v) (A.iw v) (Formalism.L2.PairingIndexBounds.F.latAd y Lb) =
      (locSp (G.P.W v) (A.iw v) Lb).map (((facQ A v y : Matrix (Fin n) (Fin n) (G.P.Qq v)).mulVecLin).restrictScalars (G.P.W v))
end GlobalTheory.TwV
end


