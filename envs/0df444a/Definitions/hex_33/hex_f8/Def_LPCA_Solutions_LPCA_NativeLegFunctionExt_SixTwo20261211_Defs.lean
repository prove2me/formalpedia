-- Prove2me | Definitions.hex_33.hex_f8.Def_LPCA_Solutions_LPCA_NativeLegFunctionExt_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_NativeLegFunctionExt_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:49:08.168588+00:00
-- url     : https://prove2.me/theorems/33f85df6-2583-509b-9604-4f6cfd223c27
-- title:
--   Native Leg Function Ext — supplementary to Theorems 2.5 and 6.2
-- statement:
--   Supplementary constructions and results for native leg function ext, published alongside the vertex-prime (Theorem 2.5) and coordinate-prime (Theorem 6.2) structure theorems; they are not used in the proofs of the two headline theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_NativeLegFunctionExt.lean, selected declarations in lines 11–31; source SHA-256 9feacec2adfe34e78d8273bca5f816f103d7377cb7345b36c23ef715948386dd; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs
import Definitions.hex_0d.hex_45.Def_LPCA_Solutions_LPCA_NativeLegAssembly_SixOne20261024_Defs
import Definitions.hex_30.hex_ad.Def_LPCA_Solutions_LPCA_NativeLegExt_SixTwo20261211_Defs

set_option autoImplicit false

namespace LPCA

open CategoryTheory

universe u

theorem nativeLegFunction_ext (R : Type u) [Ring R]
    {I : Type u} [DecidableEq I] (A : I → ModuleCat.{u} R)
    (H N : ModuleCat.{u} R) (j : ∀ i, A i ⟶ H)
    (E : H ≅ ModuleCat.of R (DirectSum I (fun i => A i)))
    (hj : ∀ i, j i ≫ E.hom = ModuleCat.ofHom (DirectSum.lof R I (fun i => A i) i))
    (f g : H → N) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (hg0 : g 0 = 0) (hgadd : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ i x, f (j i x) = g (j i x)) (x : H) : f x = g x := by
  let F : H →+ N := ⟨⟨f, hf0⟩, hfadd⟩
  let G : H →+ N := ⟨⟨g, hg0⟩, hgadd⟩
  exact DFunLike.congr_fun (nativeLegAddHom_ext R A H N j E hj F G h) x

theorem nativeLegCarrierFunction_ext (R : Type u) [Ring R]
    {I : Type u} [DecidableEq I] (A : I → ModuleCat.{u} R)
    (H : ModuleCat.{u} R) (N : Type u) [AddCommGroup N] [Module R N]
    (j : ∀ i, A i ⟶ H) (E : H ≅ ModuleCat.of R (DirectSum I (fun i => A i)))
    (hj : ∀ i, j i ≫ E.hom = ModuleCat.ofHom (DirectSum.lof R I (fun i => A i) i))
    (f g : H → N) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (hg0 : g 0 = 0) (hgadd : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ i x, f (j i x) = g (j i x)) (x : H) : f x = g x :=
  nativeLegFunction_ext R A H (ModuleCat.of R N) j E hj f g hf0 hfadd hg0 hgadd h x

end LPCA


