-- Prove2me | solution 1 for GlobalTheory.Doubling.HasIwasawa.fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:08:22.622523+00:00
-- url     : https://prove2.me/submissions/c9530377-eb20-4350-8299-1ca06d5cabb9

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_44.hex_df.Thm_GlobalTheory_Doubling_mem_KAd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
omit [NumberField E]
namespace GlobalTheory.Doubling
namespace HasIwasawa
theorem _root_.solution (hI : HasIwasawa σ Q (KAd σ Q L a)) (v : HeightOneSpectrum (𝓞 F)) :
    HasIwasawa σ Q (KFin σ Q L v) := fun g => by
  obtain ⟨p, k, hk, e⟩ := hI (emb σ Q v g)
  exact ⟨projP v p, _, (mem_KAd.1 hk).1 v, by rw [coe_projP, ← map_mul, ← e, proj_emb_self]⟩
end HasIwasawa
end GlobalTheory.Doubling
