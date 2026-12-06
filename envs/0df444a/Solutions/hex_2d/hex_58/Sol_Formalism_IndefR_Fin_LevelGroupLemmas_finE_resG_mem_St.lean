-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.finE_resG_mem_St
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:16:44.600752+00:00
-- url     : https://prove2.me/submissions/92545099-230c-49b0-b572-0ca9a0c3ff64

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_88.hex_6f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_val
import Theorems.hex_b3.hex_3f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG
import Theorems.hex_35.hex_2b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resM_conj
import Theorems.hex_32.hex_f6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_sndA_idem_int
import Theorems.hex_76.hex_5b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_toEAf_alg
import Theorems.hex_0e.hex_48.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_frGL_val__fd3268962e6d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Generic
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
end Generic
end Formalism.IndefR.Fin.LevelGroupLemmas
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Generic
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
end Generic
end Formalism.IndefR.Fin.LevelGroupLemmas
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Generic
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
end Generic
end Formalism.IndefR.Fin.LevelGroupLemmas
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {ε : AF D.host.F}
set_option maxHeartbeats 1000000
theorem solution (hε : IsIdempotentElem ε) {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)}
    (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) : Lev.finE V (resG V ε g) ∈ Formalism.L2.DIV.St β := by
  obtain ⟨y, hy⟩ := hg
  obtain ⟨α, hαv⟩ : ∃ α : Formalism.L2.Herm.intAf D.host.F D.host.E,
      (α : Lev.EAf D) = (1 : D.host.E) ⊗ₜ[D.host.F] sndA D.host.F ε :=
    ⟨Formalism.L2.DIV.adS D.host.F D.host.E ⟨sndA D.host.F ε, sndA_idem_int hε⟩, rfl⟩
  have hα : α * α = α := Subtype.ext (by
    show (α : Lev.EAf D) * α = α
    rw [hαv, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul, hε.eq])
  refine ⟨⟨resM α (y : Matrix _ _ _), resM α ((y⁻¹ : GL _ _) : Matrix _ _ _),
    by rw [resM_mul hα, Units.mul_inv, resM_one_right], by rw [resM_mul hα, Units.inv_mul, resM_one_right]⟩, ?_⟩
  apply Units.ext
  rw [frGL_val']
  have hsub : (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype α = (1 : D.host.E) ⊗ₜ[D.host.F] sndA D.host.F ε := hαv
  have hy' : (β : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) *
      (y : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)).map
        (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype *
      ((β⁻¹ : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) = (mt V g).map (toEAf D) := by
    rw [← frGL_val', hy, finE_val]
  have hββ : (β : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) *
      ((β⁻¹ : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [resM_map, resM_conj _ _ _ _ hββ, hy', hsub, finE_val, mt_resG V hε, resM_map, toEAf_alg]
