-- Prove2me | solution 1 for GlobalTheory.T.isIntegralOffPrimes_matrixStepEntryData
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:38:03.601791+00:00
-- url     : https://prove2.me/submissions/187d62f6-5554-4813-b124-af6cdef94d5e

import Mathlib
import Definitions.hex_9c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryData
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryDataStatement
import Theorems.hex_ca.hex_b1.Thm_Formalism_L2_Ker_IntOff_inv_nat
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_c8.hex_b5.Thm_Formalism_L2_Ker_IntOff_of_pow
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_13.hex_85.Thm_GlobalTheory_GO_ChRoot_psi_root
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_GO_ChRoot_qOf_pos
import Theorems.hex_2b.hex_55.Thm_GlobalTheory_KerTie_intAt_chArg_of_omPhi
import Theorems.hex_c4.hex_55.Thm_GlobalTheory_KerTie_sNum_qOf_rowSG
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_T_integralAwayFrom_moved_localDatum
import Theorems.hex_dc.hex_19.Thm_GlobalTheory_UnipVol_intOff_volN_Cbe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
namespace GlobalTheory.KerTie
theorem intOff_pow' {S : Finset ℕ} {z : ℂ} (h : IntOff S z) (n : ℕ) : IntOff S (z ^ n) := by
  induction n with
  | zero => simpa using IntOff.one
  | succ n ih => rw [pow_succ]; exact ih.mul h
end GlobalTheory.KerTie
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
namespace GlobalTheory.KerTie
theorem intOff_prod' {S : Finset ℕ} {κ : Type} (s : Finset κ) (f : κ → ℂ) (h : ∀ k ∈ s, IntOff S (f k)) :
    IntOff S (∏ k ∈ s, f k) :=
  Finset.prod_induction _ (IntOff S) (fun _ _ ha hb => ha.mul hb) IntOff.one h
end GlobalTheory.KerTie
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
namespace GlobalTheory.KerTie
theorem intOff_xiEntry : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ j, ∃ e, Formalism.L2.Col.IsMu0 t.Ch t.seam.σ₀ e j (t.glob.mu0 j)) → (∀ (j : Fin D.R.m) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 t.X.E)), (∀ i, ((t.Pr.g i : ℕ) : 𝓞 t.X.E) ∉ v.asIdeal) → t.seam.σ₀ (t.Ch.muVal j v : t.X.K) = (((t.glob.mu0 j).val v : ℂˣ) : ℂ)) → ∀ u μ, (∀ k, D.host.g k ∉ Y.Qp μ) → ∀ (i : ℕ), i < t.m2 → ∀ al be p p' x, IntOff (t.O u μ).S (t.seam.σ₀ (XiEntry (u := t.word u) t.Ch t.sel (t.tup μ) (t.cst μ) (t.idx μ) i al be p p' x)) := by
  intro D L hT Gi Gl K Y cX ex t hmu hval u μ hg i hi al be p p' x
  have hL := t.idx_ok μ
  have hm := hL.hm
  unfold XiEntry
  rw [map_mul, map_prod]
  refine IntOff.mul ?_ (intOff_prod' _ _ fun P _ => ?_)
  · unfold phiT
    split_ifs
    · simpa using IntOff.one
    · simpa using IntOff.zero
  · have hq := GlobalTheory.KerTie.sNum_qOf_rowSG D L hT Gi Gl K Y cX ex t u μ P
    have hst : P.1 ∈ t.Pr.vGs → (t.idx μ).h i al P ∈ stabL t.X.E _ (lamYat (Pr := t.Pr) i P.1) ∧
        (t.idx μ).h (i + 1) be P ∈ stabL t.X.E _ (lamYat (Pr := t.Pr) (i + 1) P.1) :=
      fun hP => ⟨hL.stabG i al P hP, hL.stabG (i + 1) be P hP⟩

    have hom : ∀ y, IntOff (t.O u μ).S (t.seam.σ₀ (omPhi t.Ch t.sel (t.tup μ) (t.cst μ) i P
        ((t.idx μ).h i al P) ((t.idx μ).h (i + 1) be P) y)) := fun y =>
      GlobalTheory.T.integralAwayFrom_moved_localDatum D L hT Gi Gl K Y cX ex t hmu hval u μ hg i (by omega) P _ _ hst y
    unfold XiAt E1at Loc.E1
    rw [map_mul, map_mul, map_sum]
    refine IntOff.mul (GlobalTheory.UnipVol.intOff_volN_Cbe D L hT Gi Gl K Y cX ex t u μ i P _) (IntOff.mul ?_ (IntOff.sum _ _ fun s _ => ?_))
    · rw [map_pow, map_inv₀, map_pow, map_natCast, ← inv_pow]
      exact intOff_pow' (intOff_pow' (IntOff.inv_nat hq) _) _
    · generalize Loc.xx1 _ s = y
      by_cases h0 : omPhi t.Ch t.sel (t.tup μ) (t.cst μ) i P ((t.idx μ).h i al P) ((t.idx μ).h (i + 1) be P) y = 0
      · rw [h0, zero_mul, map_zero]
        exact IntOff.zero
      · rw [map_mul]
        refine (hom _).mul (IntOff.of_pow (n := qOf P.1 ^ (t.cst μ).D P) (pow_pos (GlobalTheory.GO.ChRoot.qOf_pos _) _) ?_)
        rw [← map_pow, GlobalTheory.GO.ChRoot.psi_root hL.cst_ok P _ (intAt_chArg_of_omPhi hL hi al be P h0), map_one]
end GlobalTheory.KerTie
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ j, ∃ e, Formalism.L2.Col.IsMu0 t.Ch t.seam.σ₀ e j (t.glob.mu0 j)) → (∀ (j : Fin D.R.m) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 t.X.E)), (∀ i, ((t.Pr.g i : ℕ) : 𝓞 t.X.E) ∉ v.asIdeal) → t.seam.σ₀ (t.Ch.muVal j v : t.X.K) = (((t.glob.mu0 j).val v : ℂˣ) : ℂ)) → ∀ u μ, (∀ k, D.host.g k ∉ Y.Qp μ) → ∀ (i : ℕ), i < t.m2 → ∀ al be p p' x, IntOff (t.O u μ).S (t.seam.σ₀ (XiEntry (u := t.word u) t.Ch t.sel (t.tup μ) (t.cst μ) (t.idx μ) i al be p p' x)) := by
  first | exact @GlobalTheory.KerTie.intOff_xiEntry | exact GlobalTheory.KerTie.intOff_xiEntry | (intros; apply GlobalTheory.KerTie.intOff_xiEntry <;> assumption)
