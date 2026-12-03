-- Prove2me | Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:15:03.380876+00:00
-- url     : https://prove2.me/theorems/ea479ea5-42fa-5e4d-81cd-012dd666d21b
-- title:
--   Lev Gap Loc
-- statement:
--   Definitions and structural lemmas for Lev Gap Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLoc.lean

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
section Core
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
structure SplitCore (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) where
  φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F
  sig : ∀ x, φ (sigR σ (v.adicCompletion F) x) = swapR _ (φ x)
  alg : ∀ c : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] c) = (c, c)
  int : ∀ x, x ∈ intV E v ↔ (φ x).1 ∈ v.adicCompletionIntegers F ∧ (φ x).2 ∈ v.adicCompletionIntegers F
def SplitAt.core {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} {a : E} (s : SplitAt σ v a) : SplitCore σ v :=
  ⟨s.φ, s.sig, s.alg, s.int⟩
end Core
section SC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def SplitCore.swap {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (s : SplitCore σ v) : SplitCore σ v where
  φ := s.φ.trans RingEquiv.prodComm
  sig x := by
    show ((s.φ (sigR σ _ x)).2, (s.φ (sigR σ _ x)).1) = _
    rw [s.sig]; rfl
  alg c := by
    show ((s.φ _).2, (s.φ _).1) = _
    rw [s.alg]
  int x := by
    rw [s.int x, and_comm]; rfl
end SC
section HostSplit
open Formalism.MainNotions.Gaps.LevGap
variable {R : Ranks} (H : Host R)
end HostSplit
section IwGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
end IwGen
section IwHost
variable {R : Ranks} (H : Host R)
end IwHost
section FM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def fm_swap {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (s : SplitCore σ v) : SplitCore σ v where
  φ := s.φ.trans RingEquiv.prodComm
  sig x := by
    show swapR _ (s.φ (sigR σ _ x)) = swapR _ (swapR _ (s.φ x))
    rw [s.sig]
  alg c := by
    show Prod.swap (s.φ _) = _
    rw [s.alg]; rfl
  int x := by
    rw [s.int x]; exact and_comm
def fm_pr {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (s : SplitCore σ v) :
    intV E v →+* v.adicCompletionIntegers F :=
  { toFun := fun x => ⟨(s.φ x).1, ((s.int x).1 x.2).1⟩
    map_one' := Subtype.ext (by
      show (s.φ (1 : E ⊗[F] v.adicCompletion F)).1 = 1
      rw [map_one]; rfl)
    map_mul' := fun x y => Subtype.ext (by
      show (s.φ ((x : E ⊗[F] v.adicCompletion F) * y)).1 = (s.φ x).1 * (s.φ y).1
      rw [map_mul]; rfl)
    map_zero' := Subtype.ext (by
      show (s.φ (0 : E ⊗[F] v.adicCompletion F)).1 = 0
      rw [map_zero]; rfl)
    map_add' := fun x y => Subtype.ext (by
      show (s.φ ((x : E ⊗[F] v.adicCompletion F) + y)).1 = (s.φ x).1 + (s.φ y).1
      rw [map_add]; rfl) }
def fm_rho {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (s : SplitCore σ v) :
    intV E v →+* IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  (IsLocalRing.residue _).comp (fm_pr s)
variable {k : ℕ} (P : Par F E k)
end FM
section Final
variable {R : Ranks} (H : Host R)
end Final
end Formalism.MainNotions.Gaps.LG
end


