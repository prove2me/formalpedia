-- Prove2me | Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
-- name    : GroundTheory_ProfiniteCohomology_CompactSupportCohomology
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:57.844669+00:00
-- url     : https://prove2.me/theorems/52f955a4-4ca3-5d53-9a21-4d343a052f36
-- title:
--   Compact Support Cohomology
-- statement:
--   Definitions and structural lemmas for Compact Support Cohomology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_29.hex_16.Thm_GroundTheory_ProfCoh_homologyMap_piLift_piHomologyIso_hom
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_7e.hex_78.Thm_GroundTheory_ProfCoh_mappingCoconeNat_shortExact_mapShortComplex
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
section PiMap
variable {k : Type u} [CommRing k] {ι : Type u}
noncomputable def piMap {K K' : ι → CochainComplex (ModuleCat.{u} k) ℕ} (g : ∀ v, K v ⟶ K' v) :
    piComplex K ⟶ piComplex K' :=
  piLift fun v => piProj K v ≫ g v
@[reassoc (attr := simp)]
theorem piLift_piMap {M : CochainComplex (ModuleCat.{u} k) ℕ}
    {K K' : ι → CochainComplex (ModuleCat.{u} k) ℕ} (h : ∀ v, M ⟶ K v) (g : ∀ v, K v ⟶ K' v) :
    piLift h ≫ piMap g = piLift fun v => h v ≫ g v :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
@[reassoc (attr := simp)]
theorem piMap_piProj {K K' : ι → CochainComplex (ModuleCat.{u} k) ℕ} (g : ∀ v, K v ⟶ K' v)
    (v : ι) : piMap g ≫ piProj K' v = piProj K v ≫ g v :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
noncomputable def piShortComplex (S : ι → ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)) :
    ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (piMap fun v => (S v).f) (piMap fun v => (S v).g)
    (HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun v => hom_apply_hom_apply_of_comp_eq (congrArg (·.f n) (S v).zero) (x v)))
theorem piShortComplex_shortExact {S : ι → ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
    (hS : ∀ v, (S v).ShortExact) : (piShortComplex S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    have h := fun v => (HomologicalComplex.shortExact_iff_degreewise_shortExact (S v)).1 (hS v) n
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro (x : ∀ v, (S v).X₂.X n) hx
      have e : ∀ v, ∃ y : (S v).X₁.X n, ((S v).f.f n).hom y = x v := fun v => by
        have ev := (h v).exact
        rw [ShortComplex.moduleCat_exact_iff] at ev
        exact ev (x v) (congrFun hx v)
      choose y hy using e
      exact ⟨show ∀ v, (S v).X₁.X n from y, funext hy⟩
    · exact (ModuleCat.mono_iff_injective _).2 fun (x x' : ∀ v, (S v).X₁.X n) hxx =>
        funext fun v => (ModuleCat.mono_iff_injective _).1 (h v).mono_f (congrFun hxx v)
    · refine (ModuleCat.epi_iff_surjective _).2 fun (z : ∀ v, (S v).X₃.X n) => ?_
      have e : ∀ v, ∃ y : (S v).X₂.X n, ((S v).g.f n).hom y = z v := fun v =>
        (ModuleCat.epi_iff_surjective _).1 (h v).epi_g (z v)
      choose y hy using e
      exact ⟨show ∀ v, (S v).X₂.X n from y, funext hy⟩
end PiMap
section CompactSupport
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
section LongExactSequence
variable (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
noncomputable def compactToGlobal (n : ℕ) : compactCohomology φ A Aᵥ a n ⟶ cohomology A n :=
  HomologicalComplex.homologyMap (mappingCoconeNat.fst (localRes φ A Aᵥ a)) n
noncomputable def globalToLocal (n : ℕ) :
    cohomology A n ⟶ ModuleCat.of k (∀ v, cohomology (Aᵥ v) n) :=
  ModuleCat.ofHom (LinearMap.pi fun v =>
    (cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (a v) n).hom)
noncomputable abbrev localCohomologyIso (n : ℕ) :
    (piComplex fun v => cochainsComplex (Aᵥ v)).homology n ≅
      ModuleCat.of k (∀ v, cohomology (Aᵥ v) n) :=
  piHomologyIso _ n
theorem homologyMap_localRes_localCohomologyIso_hom (n : ℕ) :
    HomologicalComplex.homologyMap (localRes φ A Aᵥ a) n ≫ (localCohomologyIso Aᵥ n).hom =
      globalToLocal φ A Aᵥ a n :=
  homologyMap_piLift_piHomologyIso_hom _ _ n
noncomputable def localToCompact (n : ℕ) :
    ModuleCat.of k (∀ v, cohomology (Aᵥ v) n) ⟶ compactCohomology φ A Aᵥ a (n + 1) :=
  (localCohomologyIso Aᵥ n).inv ≫ mappingCoconeNat.homologyδ (localRes φ A Aᵥ a) n
@[reassoc (attr := simp)]
theorem compactToGlobal_globalToLocal (n : ℕ) :
    compactToGlobal φ A Aᵥ a n ≫ globalToLocal φ A Aᵥ a n = 0 := by
  have h := mappingCoconeNat.homologyMap_fst_homologyMap_assoc (localRes φ A Aᵥ a) n
    (localCohomologyIso Aᵥ n).hom
  rw [homologyMap_localRes_localCohomologyIso_hom, zero_comp] at h
  exact h
@[reassoc (attr := simp)]
theorem globalToLocal_localToCompact (n : ℕ) :
    globalToLocal φ A Aᵥ a n ≫ localToCompact φ A Aᵥ a n = 0 := by
  have h := mappingCoconeNat.homologyMap_homologyδ (localRes φ A Aᵥ a) n
  rw [← Iso.hom_inv_id_assoc (localCohomologyIso Aᵥ n) (mappingCoconeNat.homologyδ _ n),
    ← Category.assoc, homologyMap_localRes_localCohomologyIso_hom] at h
  exact h
@[reassoc (attr := simp)]
theorem localToCompact_compactToGlobal (n : ℕ) :
    localToCompact φ A Aᵥ a n ≫ compactToGlobal φ A Aᵥ a (n + 1) = 0 := by
  have h := congrArg ((localCohomologyIso Aᵥ n).inv ≫ ·)
    (mappingCoconeNat.homologyδ_homologyMap_fst (localRes φ A Aᵥ a) n)
  simp only [comp_zero, ← Category.assoc] at h
  exact h
end LongExactSequence
section Functoriality
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
theorem cochainsMapAlong_comp_cochainsMap {H' : Type u} [Group H'] [TopologicalSpace H']
    [IsTopologicalGroup H'] (ψ : H' →* G) (hψ : Continuous ψ)
    {A' B' : Rep.{u} k H'} [IsDiscreteRep A'] [IsDiscreteRep B'] (a' : Rep.res ψ A ⟶ A')
    (b' : Rep.res ψ B ⟶ B') (g : A ⟶ B) (g' : A' ⟶ B')
    (hg : a' ≫ g' = (Rep.resFunctor ψ).map g ≫ b') :
    cochainsMapAlong ψ hψ a' ≫ cochainsMap g' = cochainsMap g ≫ cochainsMapAlong ψ hψ b' := by
  ext n x : 3
  apply Subtype.ext
  funext σ
  exact congrArg (fun F : Rep.res ψ A ⟶ B' => F.hom (x.1 (⇑ψ ∘ σ))) hg
theorem localRes_naturality (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v)
    (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v) :
    localRes φ A Aᵥ a ≫ piMap (fun v => cochainsMap (gᵥ v)) =
      cochainsMap g ≫ localRes φ B Bᵥ b := by
  rw [localRes, localRes, piLift_piMap]
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun v => ?_)
  exact hom_apply_hom_apply_eq_of_comp_eq (congrArg (·.f n)
    (cochainsMapAlong_comp_cochainsMap _ (continuous_toMonoidHom (φ v)) (a v) (b v) g (gᵥ v)
      (hg v))) x
noncomputable def compactCochainsMap (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v)
    (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v) :
    compactCochains φ A Aᵥ a ⟶ compactCochains φ B Bᵥ b :=
  mappingCoconeNat.map (cochainsMap g) (piMap fun v => cochainsMap (gᵥ v))
    (localRes_naturality φ g gᵥ hg)
noncomputable def compactCohomologyMap (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v)
    (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v) (n : ℕ) :
    compactCohomology φ A Aᵥ a n ⟶ compactCohomology φ B Bᵥ b n :=
  HomologicalComplex.homologyMap (compactCochainsMap φ g gᵥ hg) n
variable (g : A ⟶ B) (gᵥ : ∀ v, Aᵥ v ⟶ Bᵥ v)
  (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ b v)
end Functoriality
section CoefficientSequence
variable (S : ShortComplex (Rep.{u} k G)) [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (Sᵥ : ∀ v, ShortComplex (Rep.{u} k (H v))) [∀ v, IsDiscreteRep (Sᵥ v).X₁]
  [∀ v, IsDiscreteRep (Sᵥ v).X₂] [∀ v, IsDiscreteRep (Sᵥ v).X₃]
  (s : ∀ v, S.map (Rep.resFunctor (φ v).toMonoidHom) ⟶ Sᵥ v)
noncomputable def localResShortComplex :
    cochainsShortComplex S ⟶ piShortComplex fun v => cochainsShortComplex (Sᵥ v) where
  τ₁ := localRes φ S.X₁ (fun v => (Sᵥ v).X₁) fun v => (s v).τ₁
  τ₂ := localRes φ S.X₂ (fun v => (Sᵥ v).X₂) fun v => (s v).τ₂
  τ₃ := localRes φ S.X₃ (fun v => (Sᵥ v).X₃) fun v => (s v).τ₃
  comm₁₂ := localRes_naturality φ S.f (fun v => (Sᵥ v).f) fun v => (s v).comm₁₂
  comm₂₃ := localRes_naturality φ S.g (fun v => (Sᵥ v).g) fun v => (s v).comm₂₃
theorem compactCohomologyMap_f_g (n : ℕ) :
    compactCohomologyMap φ S.f (fun v => (Sᵥ v).f) (fun v => (s v).comm₁₂) n ≫
      compactCohomologyMap φ S.g (fun v => (Sᵥ v).g) (fun v => (s v).comm₂₃) n = 0 :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (mappingCoconeNat.mapShortComplex (localResShortComplex φ S Sᵥ s)).zero).trans
      (HomologicalComplex.homologyMap_zero _ _ n))
variable {S Sᵥ}
theorem compactCochains_shortExact (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact) :
    (mappingCoconeNat.mapShortComplex (localResShortComplex φ S Sᵥ s)).ShortExact :=
  mappingCoconeNat.shortExact_mapShortComplex _ (cochainsShortComplex_shortExact hS)
    (piShortComplex_shortExact fun v => cochainsShortComplex_shortExact (hSᵥ v))
variable (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact)
noncomputable def compactδ (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact) (n : ℕ) :
    compactCohomology φ S.X₃ (fun v => (Sᵥ v).X₃) (fun v => (s v).τ₃) n ⟶
      compactCohomology φ S.X₁ (fun v => (Sᵥ v).X₁) (fun v => (s v).τ₁) (n + 1) :=
  (compactCochains_shortExact φ s hS hSᵥ).δ n (n + 1) rfl
end CoefficientSequence
end CompactSupport
end GroundTheory.ProfCoh


