-- Prove2me | Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:20.857529+00:00
-- url     : https://prove2.me/theorems/dddf5731-0bb5-5730-b243-f9fc0a634b4c
-- title:
--   Cokernel Coherent
-- statement:
--   Definitions and structural lemmas for Cokernel Coherent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
section Spec
variable {R : CommRingCat.{u}} {M N : (Spec (.of R)).Modules} (ψ : M ⟶ N)
def cokernelTildeIso (hM : IsIso M.fromTildeΓ) (hN : IsIso N.fromTildeΓ) :
    (tilde.functor R).obj (cokernel (moduleSpecΓFunctor.map ψ)) ≅ cokernel ψ :=
  let p : (moduleSpecΓFunctor ⋙ tilde.functor R).obj M ≅ M := @asIso _ _ _ _ M.fromTildeΓ hM
  let q : (moduleSpecΓFunctor ⋙ tilde.functor R).obj N ≅ N := @asIso _ _ _ _ N.fromTildeΓ hN
  PreservesCokernel.iso (tilde.functor R) (moduleSpecΓFunctor.map ψ) ≪≫
    cokernel.mapIso ((moduleSpecΓFunctor ⋙ tilde.functor R).map ψ) ψ p q
      (Scheme.Modules.fromTildeΓNatTrans.naturality ψ)
lemma isQuasicoherent_cokernel_spec [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (cokernel ψ).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).prop_of_iso
    (cokernelTildeIso ψ inferInstance inferInstance)
    (inferInstanceAs ((tilde.functor R).obj _).IsQuasicoherent)
end Spec
section Scheme
variable {X : Scheme.{u}} {F G : X.Modules} (φ : F ⟶ G)
lemma isQuasicoherent_restrict_cokernel [F.IsQuasicoherent] [G.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : ((cokernel φ).restrict hU.fromSpec).IsQuasicoherent := by
  let Rf := Scheme.Modules.restrictFunctor hU.fromSpec
  have : (Rf.obj F).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  have : (Rf.obj G).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  have h := isQuasicoherent_cokernel_spec (R := Γ(X, U)) (Rf.map φ)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (PreservesCokernel.iso Rf φ).symm h
instance isQuasicoherent_cokernel [F.IsQuasicoherent] [G.IsQuasicoherent] :
    (cokernel φ).IsQuasicoherent :=
  isQuasicoherent_of_restrict (cokernel φ) (fun U : X.affineOpens => (U : X.Opens))
    (iSup_affineOpens_eq_top X)
    fun U => nonempty_presentation_restrict _ U.2 (isQuasicoherent_restrict_cokernel φ U.2)
end Scheme
section Sequences
variable {C : Type*} [Category C] [Abelian C] {P Q : C} (α : P ⟶ Q)
def kerCoimSC : ShortComplex C :=
  ShortComplex.mk (kernel.ι α) (Abelian.coimage.π α) (cokernel.condition _)
def coimCokSC : ShortComplex C :=
  ShortComplex.mk (Abelian.factorThruCoimage α) (cokernel.π α) (by
    rw [← cancel_epi (Abelian.coimage.π α), ← Category.assoc, Abelian.coimage.fac, comp_zero,
      cokernel.condition])
def coimCokIsColimit :
    IsColimit (CokernelCofork.ofπ (f := Abelian.factorThruCoimage α) (cokernel.π α)
      (coimCokSC α).zero) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun b hb => cokernel.desc α b (by
      rw [← Abelian.coimage.fac α, Category.assoc, hb, comp_zero]))
    (fun b hb => cokernel.π_desc _ _ _)
    (fun b hb m hm => by
      exact (cancel_epi (cokernel.π α)).1 (by rw [hm, cokernel.π_desc]))
end Sequences
end
end GroundTheory.Arith.SchemeCoh


