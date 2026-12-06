-- Prove2me | solution 1 for GlobalTheory.T.trueColumn_chains_satisfy_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:26:54.150026+00:00
-- url     : https://prove2.me/submissions/aa20d946-1791-4a21-94ff-442448e592ae

import Mathlib
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_bc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditionsStatement
import Theorems.hex_6c.hex_65.Thm_Formalism_HermitianLatticesTheory_final_autFinite
import Theorems.hex_21.hex_ac.Thm_Formalism_L2_Col_hStd_isSymm
import Theorems.hex_0a.hex_aa.Thm_Formalism_L2_Col_hStd_pos
import Theorems.hex_0b.hex_57.Thm_Formalism_L2_Col_mem_autLat
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok
import Theorems.hex_d8.hex_34.Thm_Formalism_L2_Col_spread_shiftW
import Theorems.hex_9d.hex_f4.Thm_Formalism_L2_Col_unimod_finite
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_Mem_Base_wts_isOk
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_idx0
import Theorems.hex_1b.hex_cb.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_stp_ok
import Theorems.hex_61.hex_b9.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_unitary
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_Mem_Col2_GStep_Free_reRep
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_Mem_Col2_N_mem_gamRanks
import Theorems.hex_26.hex_94.Thm_GlobalTheory_Mem_Col2_TC_rep_L_lattice
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_Mem_Col2_norm_rhoAt
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_Mem_Col2_stepAt_zero_free
import Theorems.hex_2f.hex_3d.Thm_GlobalTheory_Mem_Col2_stepY_dvd
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_40.hex_24.Thm_P2M_GlobalTheory_Mem_Col2_norm_rhoAt__3601c36e484a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
namespace Base
variable (B : Base)
end Base
end
end GlobalTheory.Mem
end
section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
namespace Base
variable (B : Base)
end Base
end
end GlobalTheory.Mem
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2
namespace TC
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
theorem _root_.GlobalTheory.Mem.Col2.ColIn.Ok.stp_zero_free (h : I.Ok) (u : B.Word) (a : I.ι) : (I.stp u a 0).Free :=
  GStep.Free.reRep (stepAt_zero_free I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) (I.Tp a) u (base_fields_primes_ok B X).1
    (base_fields_primes_ok B X).2.1 (base_fields_primes_ok B X).2.2.2.2 (h.idx_ok a).zero_G) _
end TC
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
section DGam
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end DGam
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Module
section Lat
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
end Lat
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Module
section Lat
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
end Lat
end Formalism.L2.Col
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
section DGam
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end DGam
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
section DGam
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end DGam
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
section DGam
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end DGam
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
section DGam
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end DGam
end GlobalTheory.Mem.Col2
end
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2
namespace TC
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
theorem _root_.GlobalTheory.Mem.Col2.ColIn.Ok.chIn_ok (h : I.Ok) (u : B.Word) (a : I.ι) : (I.chIn u a).Ok where
  step i := h.stp_ok u a i
  rho_norm i _ c := by
    show ‖((rhoAt I.SQ I.C (I.xi a) i _ : ℂˣ) : ℂ)‖ = 1
    exact norm_rhoAt I.SQ I.C (h.xi_unitary a) i _
  rho'_norm i _ c := by
    show ‖((rhoAt' I.SQ I.C (I.xi a) i _ : ℂˣ) : ℂ)‖ = 1
    exact norm_rhoAt' I.SQ I.C (h.xi_unitary a) i _
  DG_pos := DGam_pos (posStar_of_ok (base_fields_primes_ok B X).1) B.R
  dvd_DG i hi c := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hf := h.stp_zero_free u a
      haveI : Subsingleton ((I.stp u a 0).Stab c) :=
        ⟨fun x y => Subtype.ext ((hf c.1 x.1 _ x.2).trans (hf c.1 y.1 _ y.2).symm)⟩
      rw [Nat.card_unique]
      exact one_dvd _
    · exact stepY_dvd _ _ _ _ ((I.Tp a).pref u i) (base_fields_primes_ok B X).1 B.R (N_mem_gamRanks B.R hpos hi) c.1 ((I.stp u a i).rep c)
end TC
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2
namespace TC
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
theorem ok_chains : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ u a, (I.chIn u a).Ok ∧ Nonempty (Idx I.sel (I.tup a) (I.idx a) 0) ∧ ∀ i c, Submodule.IsLattice B.fields.E ((I.stp u a i).rep c).1.1.deco.1.L :=
  fun _ h u a => ⟨h.chIn_ok u a, h.idx0 a, fun i c => rep_L_lattice u a i c⟩
end TC
end GlobalTheory.Mem.Col2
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ u a, (I.chIn u a).Ok ∧ Nonempty (Idx I.sel (I.tup a) (I.idx a) 0) ∧ ∀ i c, Submodule.IsLattice B.fields.E ((I.stp u a i).rep c).1.1.deco.1.L := by
  first | exact @GlobalTheory.Mem.Col2.TC.ok_chains | exact GlobalTheory.Mem.Col2.TC.ok_chains | (intros; apply GlobalTheory.Mem.Col2.TC.ok_chains <;> assumption)
