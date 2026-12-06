-- Prove2me | solution 1 for GlobalTheory.T.definiteUnitary_classSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:54:48.246538+00:00
-- url     : https://prove2.me/submissions/8d5cd435-97bc-4827-a129-8fcc1e104785

import Mathlib
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_53.hex_ef.Thm_Formalism_UG_Final_StdFormDef
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_DefU_ClassFin_AEq_symm_sig
import Theorems.hex_68.hex_a2.Thm_GlobalTheory_DefU_ClassFin_assemble
import Theorems.hex_dc.hex_d0.Thm_GlobalTheory_DefU_ClassFin_cT_pFin
import Theorems.hex_9c.hex_1c.Thm_GlobalTheory_DefU_ClassFin_continuous_adMap
import Theorems.hex_69.hex_00.Thm_GlobalTheory_DefU_ClassFin_continuous_finGL
import Theorems.hex_8a.hex_0e.Thm_GlobalTheory_DefU_ClassFin_finGL_pFin
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_DefU_ClassFin_mul_inv_mem_infU
import Theorems.hex_48.hex_9e.Thm_GlobalTheory_DefU_ClassFin_toGL_rat
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_Mass_finiteClasses_unitary
import Theorems.hex_46.hex_cd.Thm_GlobalTheory_Mass_isCompact_stdLevel
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel
import Theorems.hex_75.hex_94.Thm_GlobalTheory_Mass_topGroup_fin
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
section Corner
variable {R S T : Type}
variable [CommRing R] [CommRing S] [CommRing T] {a : ℕ}
end Corner
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
omit [IsTotallyComplex E]
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
section Corner
variable {R S T : Type}
variable [CommRing R] [CommRing S] [CommRing T] {a : ℕ}
end Corner
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
end GlobalTheory.CuspRep
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Characters
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif)
end Characters
end GlobalTheory.LFun
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Base
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "AF" => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
theorem continuous_finAdEquiv : Continuous (finAdEquiv F E) := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology AF (AF ⊗[F] E) := ⟨rfl⟩
  letI : Algebra AF (FiniteAdeleRing (𝓞 E) E) := (GlobalTheory.AdeleBaseChange.adMap F E).toAlgebra
  haveI : ContinuousSMul AF (FiniteAdeleRing (𝓞 E) E) := continuousSMul_of_algebraMap _ _ continuous_adMap
  let f : AF ⊗[F] E →ₗ[AF] FiniteAdeleRing (𝓞 E) E :=
    { toFun := finAdEquiv F E
      map_add' := map_add _
      map_smul' := fun r y => by
        induction y using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | add a b ha hb => simp only [smul_add, map_add, ha, hb]
        | tmul a x =>
          change toFinAd F E ((r * a) ⊗ₜ[F] x) = GlobalTheory.AdeleBaseChange.adMap F E r * toFinAd F E (a ⊗ₜ[F] x)
          rw [toFinAd_tmul, toFinAd_tmul, map_mul, mul_assoc] }
  exact IsModuleTopology.continuous_of_linearMap f
end Base
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
theorem continuous_toFin : Continuous (toFin E n) := by
  have h1 : Continuous (GeneralLinearGroup.map (AEq (E := E)) : GL (Fin n) _ → GL (Fin n) (Af E)) :=
    Continuous.units_map _ (continuous_id.matrix_map continuous_finAdEquiv)
  have h2 : Continuous (toGL E n) := h1.comp continuous_subtype_val
  exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_finGL.comp h2) _) _
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
end GlobalTheory.CuspRep
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
omit [IsCMField E]
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
omit [IsCMField E]
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
theorem toFin_surjective : Function.Surjective (toFin E n) := fun k => by
  let y := GeneralLinearGroup.map (pFin E) k.1.1
  have hy : cT (conjFin (cc E)) y.val * y.val = 1 := cT_pFin k.1
  let A' : Af E →+* AFr E ⊗[Fr E] E := ((finAdEquiv (Fr E) E).symm : Af E →+* AFr E ⊗[Fr E] E)
  have hm : GeneralLinearGroup.map A' y ∈ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HR (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E) := by
    change cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AFr E) (sg E)) (GeneralLinearGroup.map A' y).val *
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR (AFr E) (1 : Matrix (Fin n) (Fin n) E) * (GeneralLinearGroup.map A' y).val =
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR (AFr E) (1 : Matrix (Fin n) (Fin n) E)
    rw [JR_one, mul_one]
    exact unitary_map A' _ _ AEq_symm_sig y.val hy
  refine ⟨⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
  have : toGL E n ⟨_, hm⟩ = y := Units.ext (Matrix.ext fun i j =>
    (finAdEquiv (Fr E) E).apply_symm_apply _)
  change finGL E n (toGL E n ⟨_, hm⟩) = _
  rw [this]
  exact finGL_pFin k
end Unitary
end GlobalTheory.DefU.ClassFin
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefU.ClassFin
section Unitary
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
variable (E n)
theorem classSet_finite (K : Subgroup (finU E n)) (hK : IsOpen (K : Set (finU E n))) :
    ∃ S : Finset (UA E n), ∀ g : UA E n, ∃ γ ∈ ratU E n, ∃ s ∈ S, ∃ x ∈ infU E n, ∃ k ∈ K,
      g = γ * s * x * (k : UA E n) := by
  classical
  haveI := GlobalTheory.Mass.topGroup_fin (sg E) (1 : Matrix (Fin n) (Fin n) E)
  let K' : Subgroup (HF E n) := K.comap (toFin E n) ⊓ GlobalTheory.Mass.stdLevel (sg E) 1
  have ho : IsOpen (K' : Set (HF E n)) :=
    (hK.preimage continuous_toFin).inter (GlobalTheory.Mass.isOpen_stdLevel _ _)
  have hc : IsCompact (K' : Set (HF E n)) :=
    (GlobalTheory.Mass.isCompact_stdLevel _ _ (by simp)).of_isClosed_subset (K'.isClosed_of_isOpen ho) Set.inter_subset_right
  have hcm : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt (Fr E) E (sg E) :=
    ⟨inferInstance, inferInstance, Algebra.IsQuadraticExtension.finrank_eq_two _ E,
      fun τ x => IsCMField.complexEmbedding_complexConj E τ x⟩
  have hstd := Formalism.UG.Final.StdFormDef (Fr E) E (Fin n) (sg E)
    (fun τ => RingHom.ext fun x => IsCMField.complexEmbedding_complexConj E τ x)
    (fun e he => ⟨⟨e, (IsCMField.complexConj_eq_self_iff E e).1 he⟩, rfl⟩) inferInstance
  have hnd : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND (sg E) (1 : Matrix (Fin n) (Fin n) E) :=
    ⟨fun i j => congrFun₂ hstd.1 i j, by simp⟩
  have hf := (GlobalTheory.Mass.finiteClasses_unitary hcm hnd hstd.2.1 hc ho).1
  haveI := Fintype.ofFinite (ClassSet (GlobalTheory.Mass.ratIn (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E)) K')
  refine ⟨Finset.univ.image fun c : ClassSet (GlobalTheory.Mass.ratIn (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E)) K' =>
    ((toFin E n (Quotient.out c) : finU E n) : UA E n), fun g => ?_⟩
  let f : finU E n := ⟨⟨finGL E n (GeneralLinearGroup.map (pFin E) g.1), finGL_mem_UA _ (cT_pFin g)⟩, pInf_finGL _⟩
  obtain ⟨h, hh⟩ := toFin_surjective f
  obtain ⟨a, b, ha, hb, e⟩ := DoubleCoset.mk_out_eq_mul
    (GlobalTheory.Mass.ratIn (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E)) K' h
  obtain ⟨γ, hγ, hγe⟩ := toGL_rat a⁻¹ (inv_mem ha)
  have hout : h = a⁻¹ * Quotient.out (DoubleCoset.mk (GlobalTheory.Mass.ratIn (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E)) K' h) * b⁻¹ := by
    rw [e]
    group
  have hbK : b⁻¹ ∈ K' := inv_mem hb
  have hmap : ∀ t : HF E n, GeneralLinearGroup.map (pFin E) ((toFin E n t : finU E n) : UA E n).1 = toGL E n t :=
    fun t => pFin_finGL _
  obtain ⟨x, hx, hg⟩ := assemble (g := g) (γ := γ) (f₁ := ((toFin E n a⁻¹ : finU E n) : UA E n))
    (s := ((toFin E n (Quotient.out (DoubleCoset.mk (GlobalTheory.Mass.ratIn (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E)) K' h)) : finU E n) : UA E n))
    (k := ((toFin E n b⁻¹ : finU E n) : UA E n)) (x₀ := g * (f : UA E n)⁻¹)
    (x₁ := γ * ((toFin E n a⁻¹ : finU E n) : UA E n)⁻¹)
    (mul_inv_mem_infU (pFin_finGL _).symm) (mul_inv_mem_infU (hγe.trans (hmap _).symm)) (SetLike.coe_mem _)
    (by
      have : (f : UA E n) = _ * _ * _ := congrArg Subtype.val (hh.symm.trans (congrArg (toFin E n) hout |>.trans
        ((map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _)))))
      rw [← this, inv_mul_cancel_right])
    (by group)
  exact ⟨γ, hγ, _, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, x, hx, _, hbK.1, hg⟩
end Unitary
end GlobalTheory.DefU.ClassFin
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
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (K : Subgroup (finU E n)), IsOpen (K : Set (finU E n)) → ∃ S : Finset (UA E n), ∀ g : UA E n, ∃ γ ∈ ratU E n, ∃ s ∈ S, ∃ x ∈ infU E n, ∃ k ∈ K, g = γ * s * x * (k : UA E n) := by
  first | exact @GlobalTheory.DefU.ClassFin.classSet_finite | exact GlobalTheory.DefU.ClassFin.classSet_finite | (intros; apply GlobalTheory.DefU.ClassFin.classSet_finite <;> assumption)
