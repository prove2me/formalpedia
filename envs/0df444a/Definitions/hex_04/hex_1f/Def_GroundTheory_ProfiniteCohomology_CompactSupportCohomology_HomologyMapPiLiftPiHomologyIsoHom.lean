-- Prove2me | Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
-- name    : GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:55:56.981738+00:00
-- url     : https://prove2.me/theorems/041fbc8f-39c9-5aba-9bf4-6cf8ec038780
-- title:
--   Homology Map Pi Lift Pi Homology Iso Hom
-- statement:
--   Definitions and structural lemmas for Homology Map Pi Lift Pi Homology Iso Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
section Pi
variable {ι : Type u} (K : ι → CochainComplex (ModuleCat.{u} k) ℕ)
theorem piComplex_d_hom_apply' (i j : ℕ) (x : (piComplex K).X i) (v : ι) :
    ((piComplex K).d i j).hom x v = ((K v).d i j).hom (x v) := by
  by_cases h : i + 1 = j
  · subst h
    exact piComplex_d_hom_apply K i x v
  · rw [(piComplex K).shape i j h, (K v).shape i j h]
    rfl
noncomputable def piProj (v : ι) : piComplex K ⟶ K v :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.proj v)) fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => (piComplex_d_hom_apply K n x v).symm)
noncomputable def piHomologyToPi (n : ℕ) :
    (piComplex K).homology n ⟶ ModuleCat.of k (∀ v, (K v).homology n) :=
  ModuleCat.ofHom (LinearMap.pi fun v => (HomologicalComplex.homologyMap (piProj K v) n).hom)
theorem piHomologyToPi_hom_apply (n : ℕ) (h : (piComplex K).homology n) (v : ι) :
    (piHomologyToPi K n).hom h v = (HomologicalComplex.homologyMap (piProj K v) n).hom h :=
  rfl
theorem piHomologyToPi_bijective (n : ℕ) : Function.Bijective (piHomologyToPi K n).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((piComplex K).homologyπ n)).1 inferInstance h
    have hv : ∀ v, ∃ y : (K v).X ((ComplexShape.up ℕ).prev n),
        ((K v).d _ n).hom y =
          ((K v).iCycles n).hom ((HomologicalComplex.cyclesMap (piProj K v) n).hom c) := by
      intro v
      refine (homologyπ_eq_zero_iff _ _).1 ?_
      rw [← homologyMap_homologyπ_apply]
      exact congrFun hh v
    choose y hy using hv
    refine (homologyπ_eq_zero_iff _ c).2 ⟨show (piComplex K).X _ from y, funext fun v => ?_⟩
    rw [piComplex_d_hom_apply', hy v, iCycles_cyclesMap_apply]
    rfl
  · intro h
    have hv : ∀ v, ∃ c : (K v).cycles n, ((K v).homologyπ n).hom c = h v :=
      fun v => (ModuleCat.epi_iff_surjective ((K v).homologyπ n)).1 inferInstance (h v)
    choose c hc using hv
    obtain ⟨c', hc'⟩ := exists_iCycles_eq (K := piComplex K)
      (show (piComplex K).X n from fun v => ((K v).iCycles n).hom (c v)) (by
        rw [CochainComplex.next]
        funext v
        rw [piComplex_d_hom_apply]
        exact iCycles_d_apply _ n (n + 1) (c v))
    refine ⟨((piComplex K).homologyπ n).hom c', funext fun v => ?_⟩
    rw [piHomologyToPi_hom_apply, homologyMap_homologyπ_apply, ← hc v]
    congr 1
    apply (ModuleCat.mono_iff_injective ((K v).iCycles n)).1 inferInstance
    rw [iCycles_cyclesMap_apply, hc']
    rfl
noncomputable def piHomologyIso (n : ℕ) :
    (piComplex K).homology n ≅ ModuleCat.of k (∀ v, (K v).homology n) :=
  (LinearEquiv.ofBijective (piHomologyToPi K n).hom (piHomologyToPi_bijective K n)).toModuleIso
end Pi
end GroundTheory.ProfCoh


