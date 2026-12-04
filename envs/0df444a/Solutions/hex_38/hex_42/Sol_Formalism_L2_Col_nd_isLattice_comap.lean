-- Prove2me | solution 1 for Formalism.L2.Col.nd_isLattice_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:06:20.530493+00:00
-- url     : https://prove2.me/submissions/397d1256-70d1-49ce-b096-b97fe136ad45

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_68.Thm_Formalism_L2_DIV_lc_exists_smul_mem
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.Col
theorem _root_.solution {L : Submodule (𝓞 K) V} (hL : Submodule.IsLattice K L) (U : Submodule K V) :
    Submodule.IsLattice K (L.comap (U.subtype.restrictScalars (𝓞 K))) := by
  constructor
  · have h1 : Module.Finite (𝓞 K) L := Module.Finite.iff_fg.mpr hL.fg
    have h2 : IsNoetherian (𝓞 K) L := isNoetherian_of_isNoetherianRing_of_finite (𝓞 K) L
    let f : L.comap (U.subtype.restrictScalars (𝓞 K)) →ₗ[𝓞 K] L :=
      { toFun := fun x => ⟨((x : U) : V), x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Injective f := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : V)) hxy))
    exact Module.Finite.iff_fg.mp (Module.Finite.of_injective f hf)
  · rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, hax⟩ := lc_exists_smul_mem L (x := (x : V)) (by rw [hL.span_eq_top]; trivial)
    have ha' : algebraMap (𝓞 K) K a ≠ 0 := by
      rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    have h1 : a • x ∈ Submodule.span K ((L.comap (U.subtype.restrictScalars (𝓞 K)) : Submodule (𝓞 K) U) : Set U) :=
      Submodule.subset_span hax
    have h2 := Submodule.smul_mem _ (algebraMap (𝓞 K) K a)⁻¹ h1
    rwa [← algebraMap_smul K a x, smul_smul, inv_mul_cancel₀ ha', one_smul] at h2
end Formalism.L2.Col
