-- Prove2me | Definitions.hex_30.hex_ad.Def_LPCA_Solutions_LPCA_NativeLegExt_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_NativeLegExt_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:48:54.731693+00:00
-- url     : https://prove2.me/theorems/30ad374f-115b-5fdb-8a86-dd5e27d86afe
-- title:
--   Native Leg Ext — Theorem 2.5 and 6.2 development
-- statement:
--   Selected constructions and results for native leg ext, part of the development underlying the vertex-prime (Theorem 2.5) and coordinate-prime (Theorem 6.2) structure theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Additive maps out of a module with an exhaustive direct-sum decomposition agree if they agree on every summand inclusion.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_NativeLegExt.lean, selected declarations in lines 13–34; source SHA-256 e45c35995cb0d72500ffe5b925f28aa7f59b36a2bb49a159e40f68aed4a83759; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs
import Definitions.hex_0d.hex_45.Def_LPCA_Solutions_LPCA_NativeLegAssembly_SixOne20261024_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

open CategoryTheory

universe u

/-- Additive maps out of a graded module agree if they agree on its native
homogeneous legs. This avoids unfolding a concrete grading inverse. -/
theorem nativeLegAddHom_ext (R : Type u) [Ring R]
    {I : Type u} [DecidableEq I] (A : I → ModuleCat.{u} R)
    (H N : ModuleCat.{u} R) (j : ∀ i, A i ⟶ H)
    (E : H ≅ ModuleCat.of R (DirectSum I (fun i => A i)))
    (hj : ∀ i, j i ≫ E.hom = ModuleCat.ofHom (DirectSum.lof R I (fun i => A i) i))
    (f g : H →+ N) (h : ∀ i x, f (j i x) = g (j i x)) : f = g := by
  let F := nativeLegAssemblyEquiv R A A (fun i => Iso.refl (A i)) H j E hj
  have hfg : f.comp F.toAddMonoidHom = g.comp F.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    change f (F (DirectSum.lof R I (fun i => A i) i x)) =
      g (F (DirectSum.lof R I (fun i => A i) i x))
    have hF : F (DirectSum.lof R I (fun i => A i) i x) = j i x :=
      nativeLegAssemblyEquiv_lof R A A (fun i => Iso.refl (A i)) H j E hj i x
    rw [hF]
    exact h i x
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := F.surjective x
  exact DFunLike.congr_fun hfg z

end LPCA


