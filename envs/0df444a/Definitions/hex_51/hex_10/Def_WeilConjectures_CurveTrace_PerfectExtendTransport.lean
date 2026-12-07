-- Prove2me | Definitions.hex_51.hex_10.Def_WeilConjectures_CurveTrace_PerfectExtendTransport
-- name    : WeilConjectures_CurveTrace_PerfectExtendTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:53.244026+00:00
-- url     : https://prove2.me/theorems/5110ad84-09fc-56c6-abd9-50e0138ed268
-- title:
--   Transporting commutative squares through the comparison between mapping and extending complexes
-- statement:
--   Let $V$ be an additive functor between preadditive categories with zero objects, $K,L$ complexes indexed by $\mathbb N$ with a map $a$, and $K',L'$ complexes in the target with isomorphisms $V(K)\cong K'$, $V(L)\cong L'$ compatible with $a$ and a map $b:K'\to L'$. Through the isomorphism $\mathrm{mapExtendIso}$ ("apply $V$ then extend to $\mathbb Z$" $\cong$ "extend then apply"), the extensions of $V(a)$ and $b$ form a commutative square; it transports to any complexes $P,Q$ indexed by $\mathbb Z$ identified with the extensions of $K',L'$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transporting commutative squares through the comparison between mapping and extending complexes -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B : Type*} [Category* A] [Category* B]
  [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
  (V : A ⥤ B) [V.Additive] {K L : CochainComplex A ℕ} {K' L' : CochainComplex B ℕ}
  (eK : (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ≅ K')
  (eL : (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj L ≅ L')
  (a : K ⟶ L) (b : K' ⟶ L')
  (h : (V.mapHomologicalComplex (ComplexShape.up ℕ)).map a ≫ eL.hom = eK.hom ≫ b)

include h in
theorem mapExtendIso_map_square :
    (V.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap a ComplexShape.embeddingUpNat) ≫
      (mapExtendIso V L).hom ≫ extendMap eL.hom ComplexShape.embeddingUpNat =
    (mapExtendIso V K).hom ≫ extendMap eK.hom ComplexShape.embeddingUpNat ≫
      extendMap b ComplexShape.embeddingUpNat := by
  rw [← Category.assoc, mapExtendIso_naturality V a]
  simp only [Category.assoc]
  rw [← extendMap_comp, ← extendMap_comp, h]

variable {P Q : CochainComplex B ℤ}
  (iK : P ≅ K'.extend ComplexShape.embeddingUpNat)
  (iL : Q ≅ L'.extend ComplexShape.embeddingUpNat)
  (v : P ⟶ Q)
  (hv : v ≫ iL.hom = iK.hom ≫ extendMap b ComplexShape.embeddingUpNat)

include h hv in
theorem mapExtendIso_transport_square :
    (V.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap a ComplexShape.embeddingUpNat) ≫
      (mapExtendIso V L ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eL ≪≫ iL.symm).hom =
    (mapExtendIso V K ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eK ≪≫ iK.symm).hom ≫ v := by
  apply (cancel_mono iL.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [hv]
  simp only [Iso.inv_hom_id_assoc]
  exact mapExtendIso_map_square V eK eL a b h

end WeilConjectures.CurveTrace


