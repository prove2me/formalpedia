-- Prove2me | Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:31.45597+00:00
-- url     : https://prove2.me/theorems/adcca98c-819e-5e87-ba30-6673d6d05b94
-- title:
--   Loc Hom Val
-- statement:
--   Definitions and structural lemmas for Loc Hom Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocHomVal.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
def compV (v : HeightOneSpectrum (𝓞 F)) : AF F ⊗[F] E →ₐ[F] Fv F v ⊗[F] E :=
  Algebra.TensorProduct.map ((evalV F v).comp (sndA F)) (AlgHom.id F E)
def locHom (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (v : HeightOneSpectrum (𝓞 F)) :
    GlobalTheory.Published.SUAdelic σ J →* GL (Fin M) (Fv F v ⊗[F] E) where
  toFun h := Units.map (compV (E := E) v).toRingHom.mapMatrix.toMonoidHom (HA.mat (AF F) σ J h.1)
  map_one' := by
    change Units.map (compV (E := E) v).toRingHom.mapMatrix.toMonoidHom (1 : GL (Fin M) (AF F ⊗[F] E)) = 1
    exact map_one _
  map_mul' a b := by
    change Units.map (compV (E := E) v).toRingHom.mapMatrix.toMonoidHom
      (HA.mat (AF F) σ J a.1 * HA.mat (AF F) σ J b.1) = _
    exact map_mul _ _ _
end GlobalTheory.TamCnt


