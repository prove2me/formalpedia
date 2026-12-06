-- Prove2me | solution 1 for GlobalTheory.T.homogeneous_ideal_le_thickening
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:54.492902+00:00
-- url     : https://prove2.me/submissions/b5a87351-cc30-49b7-93ca-134570b15c53

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickening
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Definitions.hex_0c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPowStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSupStatement
import Definitions.hex_7d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousFormStatement
import Definitions.hex_7d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickeningStatement
import Theorems.hex_e0.hex_11.Thm_GlobalTheory_CompanionTheory_GE_ker_le_sup_chart
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_b1.hex_cc.Thm_GlobalTheory_T_is_pullback_of_kernel_sup
import Theorems.hex_82.hex_3e.Thm_GlobalTheory_T_mem_vanishing_ideal_iff_kills_form
import Theorems.hex_64.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_GE_thickMap_thick__2367a69dab37
import Theorems.hex_01.hex_00.Thm_P2M_GlobalTheory_ProjSpace_exists_comp_vPlus__iff_b777c0dc951b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}
theorem exists_closed_of_homogIdeal : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (N : ℕ)
    (Cs : ℕ → Scheme.{0}) (i : ∀ e, Cs e ⟶ (thickObj R I e (PO R N)).left)
    (β : ∀ e, Cs e ⟶ Cs (e + 1)),
    (∀ e, IsClosedImmersion (i e)) →
    (∀ e, IsPullback (β e) (i e) (i (e + 1)) (thickMap R I e (PO R N))) →
    ∀ (J : Ideal (MvPolynomial (Fin (N + 1)) R)), HomogIdeal J →
    (∀ e, J ≤ vanIdeal (i e ≫ thickι R I N e)) →
    (∀ e, ∀ f ∈ vanIdeal (i e ≫ thickι R I N e), ∀ k, ∃ m : ℕ, X k ^ m * f ∈
      J ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R)) →
    ∃ (C' : Scheme.{0}) (j : C' ⟶ (PO R N).left) (b : ∀ e, Cs e ⟶ C'),
      IsClosedImmersion j ∧
      (∀ e, IsPullback (b e) (i e) j (pullback.fst (PO R N).hom (thick R I e))) ∧
      ∀ e, β e ≫ b (e + 1) = b e := by
  intro R _ _ I N Cs i β hi hsq J hJ hle hge
  have hcl : ∀ e, IsClosedImmersion (i e ≫ thickι R I N e) := fun e => by
    have := hi e
    infer_instance
  have hfac : ∀ e, ∃ ψ : Cs e ⟶ GlobalTheory.ProjSpace.VPlus (homogOf J hJ),
      ψ ≫ GlobalTheory.ProjSpace.vPlusι (homogOf J hJ) = i e ≫ thickι R I N e := fun e =>
    (GlobalTheory.ProjSpace.exists_comp_vPlusι_iff (homogOf J hJ) _).2 fun k n f hf hfJ =>
      (GlobalTheory.T.mem_vanishing_ideal_iff_kills_form _ n f hf).1 (hle e hfJ) k
  choose b hb using hfac
  refine ⟨GlobalTheory.ProjSpace.VPlus (homogOf J hJ), GlobalTheory.ProjSpace.vPlusι (homogOf J hJ), b, inferInstance,
    fun e => ?_, fun e => ?_⟩
  · have hc : IsClosedImmersion (b e ≫ GlobalTheory.ProjSpace.vPlusι (homogOf J hJ)) := by
      rw [hb]
      exact hcl e
    refine GlobalTheory.T.is_pullback_of_kernel_sup _ _ _ _ (hb e) ?_
    rw [hb]
    have := hcl e
    have h1 : Scheme.Hom.ker (GlobalTheory.ProjSpace.vPlusι (homogOf J hJ)) ≤
        Scheme.Hom.ker (i e ≫ thickι R I N e) := by
      rw [← hb e]
      exact Scheme.Hom.le_ker_comp _ _
    have h2 : Scheme.Hom.ker (thickι R I N e) ≤ Scheme.Hom.ker (i e ≫ thickι R I N e) :=
      Scheme.Hom.le_ker_comp _ _
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun k => ⟨GlobalTheory.ProjSpace.chart R N k, GlobalTheory.ProjSpace.isAffineOpen_chart R N k⟩)
      (GlobalTheory.ProjSpace.iSup_chart R N) fun k => le_antisymm ?_ ?_
    · exact ker_le_sup_chart I e J hJ _ (hge e) k
    · exact (Scheme.IdealSheafData.le_def.1 (sup_le h1 h2)) _
  · refine (cancel_mono (GlobalTheory.ProjSpace.vPlusι (homogOf J hJ))).1 ?_
    rw [Category.assoc, hb, hb, ← Category.assoc, (hsq e).w, Category.assoc, thickMap_thickι]
end GlobalTheory.CompanionTheory.GE
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (N : ℕ)
    (Cs : ℕ → Scheme.{0}) (i : ∀ e, Cs e ⟶ (thickObj R I e (PO R N)).left)
    (β : ∀ e, Cs e ⟶ Cs (e + 1)),
    (∀ e, IsClosedImmersion (i e)) →
    (∀ e, IsPullback (β e) (i e) (i (e + 1)) (thickMap R I e (PO R N))) →
    ∀ (J : Ideal (MvPolynomial (Fin (N + 1)) R)), HomogIdeal J →
    (∀ e, J ≤ vanIdeal (i e ≫ thickι R I N e)) →
    (∀ e, ∀ f ∈ vanIdeal (i e ≫ thickι R I N e), ∀ k, ∃ m : ℕ, X k ^ m * f ∈
      J ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R)) →
    ∃ (C' : Scheme.{0}) (j : C' ⟶ (PO R N).left) (b : ∀ e, Cs e ⟶ C'),
      IsClosedImmersion j ∧
      (∀ e, IsPullback (b e) (i e) j (pullback.fst (PO R N).hom (thick R I e))) ∧
      ∀ e, β e ≫ b (e + 1) = b e := by
  first | exact @GlobalTheory.CompanionTheory.GE.exists_closed_of_homogIdeal | exact GlobalTheory.CompanionTheory.GE.exists_closed_of_homogIdeal | (intros; apply GlobalTheory.CompanionTheory.GE.exists_closed_of_homogIdeal <;> assumption)
