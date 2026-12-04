-- Prove2me | solution 1 for GlobalTheory.Mem.AnisoQuotient.exists_finite_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:26:33.357648+00:00
-- url     : https://prove2.me/submissions/72f7c460-16ac-4075-b7ee-9d2e6876e2a1

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_14.hex_9e.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact_mul
import Theorems.hex_c3.hex_06.Thm_GlobalTheory_DefiniteQuotient_cmExt
import Theorems.hex_f1.hex_85.Thm_GlobalTheory_DefiniteQuotient_gram_hermND
import Theorems.hex_85.hex_07.Thm_GlobalTheory_Mass_IsFinProj_map_ratIn
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_Mass_existsUnique_isFinProj
import Theorems.hex_38.hex_13.Thm_GlobalTheory_Mass_intTens_open_compact
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel
import Theorems.hex_79.hex_61.Thm_GlobalTheory_Mass_mem_stdLevel
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_Mem_ClassFinite_exists_finset_classes
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
namespace GlobalTheory.Mem.AnisoQuotient
theorem _root_.solution (D : D7) (V : HSp D) : ∃ C : Set (Af D.host.F ⊗[D.host.F] D.host.E), IsCompact C ∧
    ∀ g : GA D V, ∃ γ ∈ GQ V, ∀ B : Matrix (Fin V.rank) (Fin V.rank) D.host.E, (∀ a b, IsIntegral ℤ (B a b)) →
      ∀ a b, finPart D ((mt V (g * γ) * B.map (incA D)) a b) ∈ C := by
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : IsModuleTopology (Af D.host.F) (Af D.host.F ⊗[D.host.F] D.host.E) := ⟨rfl⟩
  haveI : IsTopologicalRing (Af D.host.F ⊗[D.host.F] D.host.E) := IsModuleTopology.isTopologicalRing (Af D.host.F) _
  obtain ⟨π, hπ, -⟩ := GlobalTheory.Mass.existsUnique_isFinProj D.sp.cm.sig V.gram
  obtain ⟨S, hS⟩ := GlobalTheory.Mem.ClassFinite.exists_finset_classes _ _ _ (GlobalTheory.DefiniteQuotient.cmExt D) _ _
    (GlobalTheory.DefiniteQuotient.gram_hermND V) _ (GlobalTheory.Mass.isOpen_stdLevel D.sp.cm.sig V.gram)
  obtain ⟨C, hC, hCe⟩ := (GlobalTheory.Mass.intTens_open_compact D.host.F D.host.E).2
  obtain ⟨C₁, hC₁, hCe₁⟩ := exists_compact_mul hC
    (S.finite_toSet.image fun s => (HA.mat (Af D.host.F) D.sp.cm.sig V.gram s⁻¹).1)
  refine ⟨C₁, hC₁, fun g => ?_⟩
  obtain ⟨γ₀, s, hs, k, hk, e⟩ := hS (π g⁻¹)
  obtain ⟨γ, hγ, hγe⟩ : (γ₀.1 : HA (Af D.host.F) D.sp.cm.sig V.gram) ∈
      (GlobalTheory.Mass.ratIn (AF D.host.F) D.sp.cm.sig V.gram).map π := by
    rw [hπ.map_ratIn]; exact γ₀.2
  refine ⟨γ, hγ, fun B hBi a b => ?_⟩
  have e' : π (g * γ) = k⁻¹ * s⁻¹ := by
    have e1 : π g⁻¹ = π γ * (s * k) := by rw [hγe]; exact e
    rw [map_mul, ← inv_inv g, map_inv, e1]; group
  generalize g * γ = x at e'
  have e3 : (mt V x).map (finPart D) = (HA.mat (Af D.host.F) D.sp.cm.sig V.gram k⁻¹).1 *
      (HA.mat (Af D.host.F) D.sp.cm.sig V.gram s⁻¹).1 := by
    have := congrArg Units.val (hπ x)
    rw [e'] at this
    exact this.symm
  have e4 : finPart D ((mt V x * B.map (incA D)) a b) =
      ((mt V x).map (finPart D) * (B.map (incA D)).map (finPart D)) a b :=
    congrFun (congrFun (Matrix.map_mul (L := mt V x) (M := B.map (incA D)) (f := finPart D)) a) b
  rw [e4, e3]
  refine hCe₁ _ ⟨s, hs, rfl⟩ _ _ (fun a b => hCe _ ((GlobalTheory.Mass.mem_stdLevel _ _ _).1 (inv_mem hk) a b).1)
    (fun a b => hCe _ ?_) a b
  exact Subring.subset_closure (Or.inl ⟨⟨B a b, ⟨_, hBi a b⟩, rfl⟩, rfl⟩)
end GlobalTheory.Mem.AnisoQuotient
