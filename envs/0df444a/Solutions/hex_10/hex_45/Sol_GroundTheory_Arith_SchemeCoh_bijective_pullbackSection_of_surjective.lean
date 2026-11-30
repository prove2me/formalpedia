-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.bijective_pullbackSection_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:46.186374+00:00
-- url     : https://prove2.me/submissions/afe3b622-9add-4c47-baa4-52be6b18904f

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_db.hex_ff.Thm_GroundTheory_Arith_Etale_existsUnique_pullbackSection
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_6e.hex_c9.Thm_GroundTheory_Arith_Etale_pullbackSection_smul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {T U : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (g : T ⟶ U) [IsAffine T] [IsAffine U]
    (N : U.Modules) [N.IsQuasicoherent] (hg : Function.Surjective g.appTop)
    (hker : ∀ a : Γ(U, ⊤), g.appTop a = 0 → ∀ n : Γ(N, ⊤), a • n = 0) :
    Function.Bijective (Etale.pullbackSection g N) := by
  constructor
  · let K := RingHom.ker g.appTop.hom
    have hM : Module.IsTorsionBySet Γ(U, ⊤) Γ(N, ⊤) (K : Set Γ(U, ⊤)) :=
      fun n a => hker a.1 a.2 n
    let _ : Module (Γ(U, ⊤) ⧸ K) Γ(N, ⊤) := hM.module
    let e := RingHom.quotientKerEquivOfSurjective (f := g.appTop.hom) hg
    let _ : Module Γ(T, ⊤) Γ(N, ⊤) := Module.compHom _ e.symm.toRingHom
    obtain ⟨ψ', hψ', -⟩ := Etale.existsUnique_pullbackSection g N Γ(N, ⊤) (AddMonoidHom.id _)
      (fun a n => by
        change a • n = e.symm (g.appTop a) • n
        have he : e.symm (g.appTop a) = Ideal.Quotient.mk K a :=
          e.symm_apply_eq.2 (RingHom.quotientKerEquivOfSurjective_apply_mk hg a).symm
        rw [he, hM.mk_smul])
    intro x y hxy
    have := congrArg ψ' hxy
    rwa [hψ', hψ'] at this
  · intro p
    let P := Γ((Scheme.Modules.pullback g).obj N, ⊤)
    let L : Submodule Γ(T, ⊤) P := Submodule.span Γ(T, ⊤) (Set.range (Etale.pullbackSection g N))
    have hL : L = ⊤ := by
      obtain ⟨ψ', -, huniq⟩ := Etale.existsUnique_pullbackSection g N (P ⧸ L) 0
        (fun a n => by simp)
      have h0 : (0 : P →ₗ[Γ(T, ⊤)] (P ⧸ L)) = ψ' := huniq 0 (fun n => by simp)
      have h1 : L.mkQ = ψ' := huniq L.mkQ (fun n => by
        simpa using (Submodule.Quotient.mk_eq_zero L).2 (Submodule.subset_span ⟨n, rfl⟩))
      rw [eq_top_iff]
      intro q _
      have := LinearMap.congr_fun (h1.trans h0.symm) q
      exact (Submodule.Quotient.mk_eq_zero L).1 this
    have hp : p ∈ L := hL ▸ Submodule.mem_top
    induction hp using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | smul s x _ hx =>
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := hg s
      exact ⟨a • n, Etale.pullbackSection_smul g N a n⟩
end GroundTheory.Arith.SchemeCoh
