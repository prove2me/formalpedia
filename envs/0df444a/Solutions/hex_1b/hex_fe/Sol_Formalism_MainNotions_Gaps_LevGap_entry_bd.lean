-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.entry_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:39:08.386338+00:00
-- url     : https://prove2.me/submissions/c76d0a09-2e4d-4d26-add5-ca9a22faf180

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_46.hex_5c.Thm_Formalism_MainNotions_Gaps_LevGap_crd_int
import Theorems.hex_ad.hex_85.Thm_Formalism_MainNotions_Gaps_LevGap_crd_natCast_mul
import Theorems.hex_67.hex_85.Thm_Formalism_MainNotions_Gaps_LevGap_latS_den
import Theorems.hex_4f.hex_8b.Thm_Formalism_MainNotions_Gaps_LevGap_stab_entry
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable {R : Type} [CommRing R] [Algebra F R] (O : Subring R)
variable [NumberField F]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (hO : ∀ t : 𝓞 F, algebraMap F R (algebraMap (𝓞 F) F t) ∈ O)
    {ι : Type} (b : Module.Basis ι F E) {m : ℕ} (β : Fin m → 𝓞 E)
    (hβ : Submodule.span ℤ (Set.range β) = ⊤) (N1 : F)
    (hN1 : ∀ j l, ∃ t : 𝓞 F, algebraMap (𝓞 F) F t = N1 * b.repr (algebraMap (𝓞 E) E (β j)) l)
    (Λ : Submodule (𝓞 E) (n → E)) (N N' : ℕ)
    (h1 : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∀ i, (N' : E) * x i ∈ intOE E) (g : GL n (E ⊗[F] R))
    (hg : g ∈ stabGL (latS (F := F) R (tensInt (F := F) R (intOE E) O) Λ)) (i j : n) (l : ι) :
    algebraMap F R (N1 * N' * N) * crd R b l ((g : Matrix n n (E ⊗[F] R)) i j) ∈ O := by
  obtain ⟨y, hy, hyi⟩ := stab_entry O Λ N h1 g hg j
  have h := crd_int O hO b β hβ N1 hN1 (latS_den O Λ N' h2 hy i) l
  rw [hyi, crd_natCast_mul, crd_natCast_mul] at h
  have e : algebraMap F R (N1 * N' * N) * crd R b l ((g : Matrix n n (E ⊗[F] R)) i j) =
      algebraMap F R N1 * ((N' : R) * ((N : R) * crd R b l ((g : Matrix n n (E ⊗[F] R)) i j))) := by
    rw [map_mul, map_mul, map_natCast, map_natCast]; ring
  rw [e]; exact h
end Formalism.MainNotions.Gaps.LevGap
