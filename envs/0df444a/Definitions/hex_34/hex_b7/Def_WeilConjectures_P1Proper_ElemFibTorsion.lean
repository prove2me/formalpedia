-- Prove2me | Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion
-- name    : WeilConjectures_P1Proper_ElemFibTorsion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:00:18.934631+00:00
-- url     : https://prove2.me/theorems/34b720df-32f7-55ac-8618-67375764b7c4
-- title:
--   Torsion sections on quasi-compact objects
-- statement:
--   The file proves that on a quasi-compact object $U$ of $X_{\text{ét}}$ every section of a torsion sheaf is killed by some integer $N>0$, introduces `topIsTerminal` (the final object of $X_{\text{ét}}$ is terminal) and `extTopEquiv`: $\operatorname{Ext}^n(\mathbb Z[X],G)\cong H^n(X,G)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion sections on quasi-compact objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Compact

variable {X : Scheme.{u}}

theorem nsmul_eq_zero_of_compact {F : SmallEtaleAbelianSheaf X}
    (hF : HenselPair.IsTorsionSheaf F) (U : X.Etale) [CompactSpace U.left]
    (s : ToType (F.obj.obj (op U))) : ∃ N : ℕ, 0 < N ∧ N • s = 0 := by
  classical
  obtain ⟨R, hR, hRs⟩ := hF U s
  obtain ⟨ι, _, W, f, -, hfR, hcov⟩ := FilteredColim.exists_affine_refinement hR
  choose n hn hns using fun α ↦ hRs (W α) (f α) (hfR α)
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨∏ α, n α, Finset.prod_pos fun α _ ↦ hn α, ?_⟩
  have hcovS : Sieve.ofArrows W f ∈ Scheme.smallEtaleTopology X U :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
      (Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨α, hα⟩ := hcov x
        exact Set.mem_iUnion.2 ⟨α, hα⟩)
  refine ProLim.sheaf_eq_zero_of_ofArrows F f hcovS _ fun α ↦ ?_
  rw [map_nsmul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ α), mul_nsmul, hns α,
    smul_zero]

end Compact

section Ext

variable {X Y : Scheme.{u}}

/-- The final object of the small étale site is terminal. -/
def topIsTerminal (X : Scheme.{u}) : IsTerminal (topEtale X) := termIsTerminal X

/-- `Extⁿ(ℤ[X], G) ≃ Hⁿ(X, G)`. -/
def extTopEquiv (G : SmallEtaleAbelianSheaf X) (n : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) G n ≃+
      SmallEtaleCohomology X G n where
  toFun e := (Ext.mk₀ (freeSheafTerminalIso _ (topIsTerminal X)).inv).comp e (zero_add n)
  invFun e := (Ext.mk₀ (freeSheafTerminalIso _ (topIsTerminal X)).hom).comp e (zero_add n)
  left_inv e := by
    simp [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  right_inv e := by
    simp [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  map_add' a b := by simp [Ext.comp_add]

end Ext

end WeilConjectures.P1Proper.ElemFib


