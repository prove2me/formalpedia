-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.LF.lfin_of_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:11:49.293924+00:00
-- url     : https://prove2.me/submissions/61f870b3-439e-40ab-93e3-6f23783dde95

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
import Definitions.hex_bb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
import Theorems.hex_2d.hex_78.Thm_PositivityTheory_RgUd_Prod_LF_sub_mem_twKer
import Theorems.hex_38.hex_60.Thm_PositivityTheory_RgUd_Prod_LF_emb_scalar_mem_levi
import Theorems.hex_e3.hex_90.Thm_PositivityTheory_RgUd_Prod_LF_emb_scalar_comm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_98.hex_f0.Thm_GroundTheory_Automorphic_Parabolic_exists_subgroupOf_congruenceSubgroup_subset
import Theorems.hex_24.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_fixedVectors_jacquetRep_congruenceSubgroup
import Theorems.hex_44.hex_b2.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_jacquetRep
import Theorems.hex_95.hex_bd.Thm_GroundTheory_Automorphic_Parabolic_isCompact_subgroupOf_levi
import Theorems.hex_64.hex_4a.Thm_GroundTheory_Automorphic_Parabolic_isOpen_subgroupOf_levi
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_5e.hex_6f.Thm_PositivityTheory_rg_gu_whit_isAdmissible_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.LF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.LF
theorem _root_.solution {n t N : ℕ} (h : n + t = N) (ψ : AddChar k Circle) {V X : Type} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup X] [Module ℂ X] (π : Representation ℂ (GL (Fin N) k) V)
    (hπ : GlobalTheory.PRep.IsAdmissible π) (ρ : Representation ℂ (GL (Fin n) k) X) (p : V →ₗ[ℂ] X)
    (hp : Function.Surjective p) (hk : twKer π (derUnip k N n) (derChar k ψ N n) ≤ LinearMap.ker p)
    (hi : ∀ g v, p (π (emb₂ k (stdSum h) (g, 1)) v) = ρ g (p v)) (a : X) :
    ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ a ∈ U ∧
      ∀ (x : kˣ), ∀ u ∈ U, ρ (GeneralLinearGroup.scalar (Fin n) x) u ∈ U := by
  obtain ⟨v, rfl⟩ := hp a
  have hF : GroundTheory.Automorphic.IsAdmissible π := (PositivityTheory.rg.gu.whit.isAdmissible_iff π).1 hπ
  have hA := GroundTheory.Automorphic.Parabolic.isAdmissible_jacquetRep (β := bb n N) hF
  let J := GroundTheory.Automorphic.Parabolic.jacquetAction k N (bb n N) π
  have hpu : ∀ u : GroundTheory.Automorphic.Parabolic.unipotentRadical k N (bb n N),
      p ∘ₗ (π.comp (GroundTheory.Automorphic.Parabolic.unipotentRadical k N (bb n N)).subtype) u = p := by
    intro u
    refine LinearMap.ext fun w => ?_
    show p (π u w) = p w
    rw [← sub_eq_zero, ← map_sub]
    exact hk (sub_mem_twKer ψ π u u.2 w)
  let pb : GroundTheory.Automorphic.Parabolic.JacquetModule k N (bb n N) π →ₗ[ℂ] X :=
    Representation.Coinvariants.lift _ p hpu
  have hpb : ∀ w, pb (Representation.Coinvariants.mk _ w) = p w := fun w =>
    Representation.Coinvariants.lift_mk _ p hpu w
  let w₀ : GroundTheory.Automorphic.Parabolic.JacquetModule k N (bb n N) π := Representation.Coinvariants.mk _ v
  let KM : ℕ → Subgroup (GroundTheory.Automorphic.Parabolic.levi k N (bb n N)) := fun m =>
    (GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k N m).subgroupOf (GroundTheory.Automorphic.Parabolic.levi k N (bb n N))
  obtain ⟨m, hm⟩ := GroundTheory.Automorphic.Parabolic.exists_subgroupOf_congruenceSubgroup_subset (F := k) (n := N)
    (β := bb n N) ((hA.1 w₀).mem_nhds (one_mem (GroundTheory.Automorphic.stabilizerOf _ w₀)))
  have hfix : w₀ ∈ GroundTheory.Automorphic.fixedVectors J (KM m) := by
    have : w₀ ∈ GroundTheory.Automorphic.fixedVectors (GroundTheory.Automorphic.Parabolic.jacquetRep k N (bb n N) π) (KM m) :=
      fun x hx => hm hx
    rwa [GroundTheory.Automorphic.Parabolic.fixedVectors_jacquetRep_congruenceSubgroup] at this
  have hfin : FiniteDimensional ℂ (GroundTheory.Automorphic.fixedVectors J (KM m)) := by
    have := hA.2 (KM m)
      (GroundTheory.Automorphic.Parabolic.isCompact_subgroupOf_levi
        (GroundTheory.Automorphic.GLnLocal.isCompact_congruenceSubgroup k N m))
      (GroundTheory.Automorphic.Parabolic.isOpen_subgroupOf_levi
        (GroundTheory.Automorphic.GLnLocal.isOpen_congruenceSubgroup k N m))
    rwa [GroundTheory.Automorphic.Parabolic.fixedVectors_jacquetRep_congruenceSubgroup] at this
  refine ⟨(GroundTheory.Automorphic.fixedVectors J (KM m)).map pb, inferInstance, ⟨w₀, hfix, hpb v⟩, ?_⟩
  rintro x _ ⟨y, hy, rfl⟩
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
  let z : GroundTheory.Automorphic.Parabolic.levi k N (bb n N) :=
    ⟨_, emb_scalar_mem_levi h x⟩
  refine ⟨J z (Representation.Coinvariants.mk _ w), ?_, ?_⟩
  · intro g hg
    have hc : g * z = z * g := Subtype.ext (emb_scalar_comm h x g g.2).symm
    show J g (J z _) = J z _
    rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply]
    exact congrArg _ (hy g hg)
  · show pb (Representation.Coinvariants.mk _ (π _ w)) = _
    rw [hpb, hpb, hi]
end PositivityTheory.RgUd.Prod.LF
