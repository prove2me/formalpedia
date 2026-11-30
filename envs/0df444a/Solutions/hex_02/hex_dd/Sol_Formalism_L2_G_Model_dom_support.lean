-- Prove2me | solution 1 for Formalism.L2.G.Model.dom_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:44.912154+00:00
-- url     : https://prove2.me/submissions/e0f28808-990f-48c4-ae8c-8c0b4cdcefbc

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Theorems.hex_b5.hex_6f.Thm_Formalism_GradedWeylDivisibility_bidetDominance
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (k n : ℕ) (ν : Fin n → ℕ) (r : ℕ) :
    dualWeyl R k n ν ≤ restrictSupport R
      {m | (∑ a : Fin k with a.val < r, rowDeg m a) ≤ ∑ t : Fin n with t.val < r, ν t} := by
  obtain ⟨b, hb, h2⟩ := sSBasis R k n ν
  rw [← hb.2.1, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨-, -, K, sz, hsz, I, hshape, -, hbm⟩ := h2 i
  rw [SetLike.mem_coe, mem_restrictSupport_iff]
  intro m hm
  have h3 := (bidetDominance R k n K sz hsz I m (by rw [← hbm]; exact hm)).1 r
  rw [hshape] at h3
  exact h3
end Formalism.L2.G.Model
