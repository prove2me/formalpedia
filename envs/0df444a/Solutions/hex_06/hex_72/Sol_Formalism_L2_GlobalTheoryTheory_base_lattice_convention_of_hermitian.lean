-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.base_lattice_convention_of_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:28.580201+00:00
-- url     : https://prove2.me/submissions/c420aff5-f771-442a-bc4c-27d1836b4a25

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Theorems.hex_b3.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_Comp_std_coords
import Theorems.hex_99.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_Comp_step_of
import Theorems.hex_f9.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_piU_ne_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ea.hex_42.Thm_Formalism_BasicNotions_Spaces_hermitianForm_base_coordinates
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {D : D7} (X : FullTied D) (u : D.what₂.Word) : AdmBRest D u (X.atT u).piU := by
  intro i hi
  set pb := conjInt D (X.atT u).piU with hpb
  have hpb0 : pb ≠ 0 := piU_ne_zero X.atT u
  have hpbE : (pb : D.host.E) = D.host.conj ((X.atT u).piU : D.host.E) := rfl
  obtain ⟨co, hco⟩ := std_coords (D.sp.X i) (X.std.1 i hi) (D.R.N i) (D.sp.X_rank i hi)
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · let K : Coord D.sp.cm (D.sp.X 0) (Fin D.R.k) := ⟨D.sp.crd0, D.sp.gram0, D.sp.hermitianForm_base_coordinates⟩
    have hΛ : IsLat (X.base.lev0 u).Lb := ⟨(X.base.lev0 u).Lb_fin, (X.base.lev0 u).Lb_span⟩
    have hy : ∀ c, ((X.base.lev0 u).y c : GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) ∈
        Formalism.UG.UPts D.sp.cm.sig K.J (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := fun c => ((X.base.lev0 u).y c).2
    have hyl : ∀ c (v : Fin D.R.k → D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F),
        v ∈ hat D.host.F (K.lat (D.clsLat u 0 c)) ↔
          (((X.base.lev0 u).y c : GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))⁻¹ :
            GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)).1 *ᵥ v ∈
            hat D.host.F (X.base.lev0 u).Lb := fun c v => (X.base.lev0 u).y_lat c v
    have hb : (X.base.lev0 u).Lb ⊔ Ideal.span {pb} • dl D.sp.cm.sig K.J (X.base.lev0 u).Lb = K.lat (D.sp.X 0).L0 :=
      (X.baseL u pb hpbE).1
    obtain ⟨L0, hL0, hc⟩ := step_of K co hco (D.clsLat u 0) (D.clsLat_lat u 0) hΛ
      (fun c => ((X.base.lev0 u).y c : GL (Fin D.R.k) _)) (fun c => by exact hy c) (fun c v => by exact hyl c v) hpb0
      (by exact hb)
    refine ⟨co, L0, hco, hL0, fun c => ?_⟩
    obtain ⟨Ln, hmem, g', hg', hcar, x, hx, hxd⟩ := hc c
    refine ⟨Ln, fun z => by rw [hmem z, hpbE], ?_⟩
    rw [X.base.det0 u c x hxd, X.relDet _ L0 Ln g' hg' hcar x hx]
  · let K : Coord D.sp.cm (D.sp.X i) (Fin (D.sp.X i).rank) := ⟨crd (D.sp.X i), (D.sp.X i).gram, hT_crd D.sp.cm (D.sp.X i)⟩
    have hΛ : IsLat (X.base.lev u i h1 hi).Lb := ⟨(X.base.lev u i h1 hi).Lb_fin, (X.base.lev u i h1 hi).Lb_span⟩
    have hy : ∀ c, ((X.base.cls u i h1 hi).y c : GL (Fin (D.sp.X i).rank) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) ∈
        Formalism.UG.UPts D.sp.cm.sig K.J (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := fun c => ((X.base.cls u i h1 hi).y c).2
    have hyl : ∀ c (v : Fin (D.sp.X i).rank → D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F),
        v ∈ hat D.host.F (K.lat (D.clsLat u i c)) ↔
          (((X.base.cls u i h1 hi).y c : GL (Fin (D.sp.X i).rank) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))⁻¹ :
            GL (Fin (D.sp.X i).rank) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)).1 *ᵥ v ∈
            hat D.host.F (X.base.lev u i h1 hi).Lb := fun c v => (X.base.cls u i h1 hi).y_lat c v
    have hb : (X.base.lev u i h1 hi).Lb ⊔ Ideal.span {pb} • dl D.sp.cm.sig K.J (X.base.lev u i h1 hi).Lb =
        K.lat (D.sp.X i).L0 := (X.baseL u pb hpbE).2 i h1 hi
    obtain ⟨L0, hL0, hc⟩ := step_of K co hco (D.clsLat u i) (D.clsLat_lat u i) hΛ
      (fun c => ((X.base.cls u i h1 hi).y c : GL (Fin (D.sp.X i).rank) _)) (fun c => by exact hy c) (fun c v => by exact hyl c v) hpb0
      (by exact hb)
    refine ⟨co, L0, hco, hL0, fun c => ?_⟩
    obtain ⟨Ln, hmem, g', hg', hcar, x, hx, hxd⟩ := hc c
    refine ⟨Ln, fun z => by rw [hmem z, hpbE], ?_⟩
    rw [X.base.detI u i h1 hi c x hxd, X.relDet _ L0 Ln g' hg' hcar x hx]
end Formalism.L2.GlobalTheoryTheory
