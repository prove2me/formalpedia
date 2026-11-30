-- Prove2me | Definitions.hex_23.hex_de.Def_Formalism_UnipotentAdelicQuotients_UnipotentAdelicCocompact
-- name    : Formalism_UnipotentAdelicQuotients_UnipotentAdelicCocompact
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:44.278804+00:00
-- url     : https://prove2.me/theorems/23deb9c3-b74e-5bd0-b7f9-f3b4e03689e0
-- title:
--   Unipotent Adelic Cocompact
-- statement:
--   Definitions and structural lemmas for Unipotent Adelic Cocompact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/UnipotentAdelicQuotients/UnipotentAdelicCocompact.lean

import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace HeckeCharacterZeroLocus
open NumberField IsDedekindDomain
def UnipotentAdelicCocompact : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F))
    (hS : IsGroupLocus S),
    (∀ (K : Type) [Field K] [Algebra F K], ∀ g ∈ zeroLocusGL S K,
      ((g : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0) →
    ∃ C : Set (locusSubgroup S hS (AdeleRing (𝓞 F) F)), IsCompact C ∧
      ∀ x : locusSubgroup S hS (AdeleRing (𝓞 F) F), ∃ γ : GL (Fin n) F, γ ∈ zeroLocusGL S F ∧ ∃ c ∈ C,
        (x : GL (Fin n) (AdeleRing (𝓞 F) F)) =
          Units.map (RingHom.mapMatrix (algebraMap F (AdeleRing (𝓞 F) F))).toMonoidHom γ *
            (c : GL (Fin n) (AdeleRing (𝓞 F) F))
end HeckeCharacterZeroLocus


