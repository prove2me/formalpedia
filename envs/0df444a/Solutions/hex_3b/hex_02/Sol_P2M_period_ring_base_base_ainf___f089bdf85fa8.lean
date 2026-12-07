-- Prove2me | solution 1 for P2M_period_ring_base_base_ainf___f089bdf85fa8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:42:00.495407+00:00
-- url     : https://prove2.me/submissions/6b5cbbb8-fd5d-4f7f-8ac5-f75eb34bfdea

import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Definitions.hex_39.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_BaseAinfPlus
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective
import Theorems.hex_dd.hex_8f.Thm_PositivityTheory_LocInh_frob_aB_apply
import Theorems.hex_34.hex_38.Thm_PositivityTheory_LocInh_frob_ainfMap_frobenius
import Theorems.hex_0f.hex_b9.Thm_PositivityTheory_LocInh_frob_phi_ainfMap
import Theorems.hex_f0.hex_e0.Thm_PositivityTheory_LocInh_loc2_map_comp
import Theorems.hex_45.hex_25.Thm_period_ring_base_BaseC_aB_ainfMap
import Theorems.hex_d5.hex_a1.Thm_period_ring_base_BaseC_map_u
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace BaseC
variable {l : ℕ} [Fact l.Prime]
theorem aB_mem (a : AInf ℂ_[l] l) : aB l a ∈ Ainf' l :=
  Subring.subset_closure (Or.inl ⟨a, rfl⟩)
end BaseC
end period_ring_base
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace BaseC
variable {l : ℕ} [Fact l.Prime]
theorem u_mem : u l ∈ Ainf' l :=
  Subring.subset_closure (Or.inr rfl)
end BaseC
end period_ring_base
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace BaseC
variable {l : ℕ} [Fact l.Prime]
theorem map_mem {f : B l →+* B l} (h1 : ∀ a, f (aB l a) ∈ Ainf' l) :
    ∀ x ∈ Ainf' l, f x ∈ Ainf' l := fun x hx =>
  (Subring.closure_le (t := (Ainf' l).comap f)).2 (by
    rintro y (⟨a, rfl⟩ | hy)
    · exact h1 a
    · rw [Set.mem_singleton_iff.1 hy]
      show f (u l) ∈ Ainf' l
      rw [map_u]
      exact u_mem) hx
end BaseC
end period_ring_base
end
end
section
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
theorem φB_comp : (Per6.φB l).comp (Per6.cB l) = (Per6.cB l).comp (ACris.phi ℂ_[l] l) :=
  loc2_map_comp _ _ _ _ _
end PositivityTheory.LocInh
end
end
section
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
variable {l}
theorem φB_cB (x : Acris) : Per6.φB l (Per6.cB l x) = Per6.cB l (ACris.phi ℂ_[l] l x) :=
  ((RingHom.comp_apply _ _ x).symm.trans (RingHom.congr_fun (φB_comp l) x)).trans
    (RingHom.comp_apply _ _ x)
end PositivityTheory.LocInh
end
end
section
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
theorem aB_frobenius (a : Ainf l) : Per6.aB l (WittVector.frobenius a) = Per6.φB l (Per6.aB l a) :=
  ((frob_aB_apply _).trans (congrArg (Per6.cB l) (frob_phi_ainfMap a))).trans
    ((φB_cB _).symm.trans (congrArg (Per6.φB l) (frob_aB_apply a).symm))
end PositivityTheory.LocInh
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace BaseC
variable {l : ℕ} [Fact l.Prime]
theorem φ_aB (a : AInf ℂ_[l] l) : φ l (aB l a) = aB l (WittVector.frobenius a) := by
  obtain ⟨b, rfl⟩ := PositivityTheory.LocInh.ainfMap_surjective (l := l) a
  rw [← PositivityTheory.LocInh.frob_ainfMap_frobenius, aB_ainfMap, aB_ainfMap]
  exact (PositivityTheory.LocInh.aB_frobenius b).symm
end BaseC
end period_ring_base
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace BaseC
variable {l : ℕ} [Fact l.Prime]
theorem ainf_φ : ∀ x ∈ Ainf' l, φ l x ∈ Ainf' l :=
  map_mem fun a => by rw [φ_aB]; exact aB_mem _
end BaseC
end period_ring_base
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
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
theorem solution (l : ℕ) [Fact l.Prime] : ∀ x ∈ Ainf' l, φ l x ∈ Ainf' l := by
  exact BaseC.ainf_φ
