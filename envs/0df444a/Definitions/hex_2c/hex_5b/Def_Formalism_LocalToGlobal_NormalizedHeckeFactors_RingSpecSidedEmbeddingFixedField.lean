-- Prove2me | Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:55:27.033136+00:00
-- url     : https://prove2.me/theorems/2c5b3578-9413-560e-b5e8-2fa1fe4e79de
-- title:
--   Ring Spec Sided Embedding Fixed Field
-- statement:
--   Definitions and structural lemmas for Ring Spec Sided Embedding Fixed Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
namespace Formalism.L2.NC
def iotaC (D : D7) (i : D.nd.Loc) : D.nd.O i →+* ℂ :=
  ((D.naut.iotaQC i).toRingHom.comp (D.naut.iotaQ i)).comp (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))
def complexEmbeddingRestrictedToSubfield (D : D7) : ↥D.LL0 →+* ℂ := D.what₂.embLL.comp D.LL0.val.toRingHom
structure NChiData (D : D7) where

  mu0 : ℕ → HC D.host.E

  etaT : HC D.host.E

  del : D.ntw.Tw → HC D.host.E

  psi : D.nd.Loc → HC D.host.E

  chiI : ∀ s, D.ntw.abelian₂ s → HC D.host.E

  embO : ∀ s, Bool → ↥D.LL0 →+* FractionRing (D.ntw.O s)
def NChiData.firstHeckeCharacter {D : D7} (K : NChiData D) (s : D.ntw.Tw) (j : ℕ) : HC D.host.E :=
  K.mu0 j * K.del s * (K.etaT)⁻¹
def NChiData.lamH {D : D7} (K : NChiData D) (s : D.ntw.Tw) (lam : D.ntw.abelian₂ s) : HC D.host.E :=
  K.mu0 (D.ntw.jL s lam) * K.del s * (K.chiI s lam)⁻¹
def NChiData.chiH {D : D7} (K : NChiData D) (a : D.nd.Loc) : HC D.host.E :=
  K.firstHeckeCharacter (D.ntw.twOf a) (D.nd.j a) * K.psi a
structure NormalizedCharacterCompatibility (D : D7) (K : NChiData D) : Prop where

  psi : ∀ a, ReadC D.nd.plOm.1 (D.ntw.psiL a) (iotaC D a) (K.psi a) 0

  del_fix : ∀ s s', D.ntw.pD s = D.ntw.pD s' → K.del s = K.del s'

  delta : ∀ s, Read D.nd.plOm.1 (D.ntw.delta s) (algebraMap (D.ntw.O0 s) (FractionRing (D.ntw.O0 s))) (D.ntw.emb0 s)
    (complexEmbeddingRestrictedToSubfield D) (K.del s) 0

  chi1 : ∀ s j (b : Bool), 1 ≤ j → j ≤ D.R.m → Read D.nd.plOm.1 (D.ntw.chi1 s j b) (algebraMap (D.ntw.O0 s) (FractionRing (D.ntw.O0 s)))
    (if b then D.ntw.emb0 s else D.ntw.emb0b s) (complexEmbeddingRestrictedToSubfield D) (K.firstHeckeCharacter s j) (-(D.R.r : ℤ))

  ringSpec_sidedEmbedding_fixedField : ∀ s (b : Bool) (x : ↥D.LL0) (y : D.ntw.O0 s),
    algebraMap (D.ntw.O0 s) (FractionRing (D.ntw.O0 s)) y = (if b then D.ntw.emb0 s else D.ntw.emb0b s) x →
    K.embO s b x = algebraMap (D.ntw.O s) (FractionRing (D.ntw.O s)) (algebraMap (D.ntw.O0 s) (D.ntw.O s) y)

  etaT_unr : ∀ P, K.etaT.Unr P

  etaT_inf : ∀ g : D.R.Psi, K.etaT.IsUnitArg (D.host.emb (g : D.R.GG))

  lamG : ∀ s lam, Read D.nd.plOm.1 (D.ntw.lamG s lam) (algebraMap (D.ntw.O s) (FractionRing (D.ntw.O s)))
    (K.embO s (D.ntw.sideL s lam)) (complexEmbeddingRestrictedToSubfield D) (K.lamH s lam) 0
section rcg
variable (D : D7)
theorem art_ker (s : D.ntw.Tw) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (hQ : ∀ v ∈ Q, v ∉ placesOver D.host.E (D.ntw.l s)) :
    (D.ntw.art s Q).ker = rcgKer D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))) := by
  ext g
  constructor
  · intro hg
    refine mem_rcgKer.2 fun A _ φ hφ => ?_
    obtain ⟨hfin, hl, hop, han, hun⟩ := hφ
    have := hfin
    obtain ⟨f, hf⟩ := D.ntw.art_univ s Q hQ A hl φ hop han (fun v hv A' hA σ hσ => hun v hv A' hA σ hσ)
    rw [← hf, MonoidHom.comp_apply, (MonoidHom.mem_ker).1 hg, map_one]
  · intro hg
    exact (mem_rcgKer.1 hg) _ (D.ntw.art s Q) ⟨inferInstance, D.ntw.RCG_l s Q, D.ntw.art_cont s Q, D.ntw.art_anti s Q,
      fun v hv A hA σ hσ => D.ntw.art_unr s Q v hv A hA σ hσ⟩
def rcgEquiv (s : D.ntw.Tw) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (hQ : ∀ v ∈ Q, v ∉ placesOver D.host.E (D.ntw.l s)) :
    D.ntw.RCG s Q ≃* RCGGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (D.ntw.art_surj s Q)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (art_ker D s Q hQ))
end rcg
end Formalism.L2.NC


