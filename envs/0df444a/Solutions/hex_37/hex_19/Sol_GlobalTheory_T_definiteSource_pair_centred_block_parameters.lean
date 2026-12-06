-- Prove2me | solution 1 for GlobalTheory.T.definiteSource_pair_centred_block_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:55.432249+00:00
-- url     : https://prove2.me/submissions/d6d5032c-8dd0-4856-89b3-ff68571b29bc

import Mathlib
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParametersStatement
import Theorems.hex_33.hex_99.Thm_Formalism_L2_NTheta_lamAt_int
import Theorems.hex_87.hex_c5.Thm_GlobalTheory_ArchRec_ParPair_al_far
import Theorems.hex_1f.hex_76.Thm_GlobalTheory_ArchRec_ParPair_al_pairwise
import Theorems.hex_77.hex_e1.Thm_GlobalTheory_ArchRec_ParPair_de_far
import Theorems.hex_35.hex_f4.Thm_GlobalTheory_ArchRec_ParPair_de_pairwise
import Theorems.hex_e9.hex_e3.Thm_GlobalTheory_ArchRec_ParPair_far
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_ArchRec_ParPair_gapGe
import Theorems.hex_4e.hex_de.Thm_GlobalTheory_ArchRec_ParPair_holPar_eq
import Theorems.hex_3e.hex_21.Thm_GlobalTheory_ArchRec_ParPair_length_al
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_ArchRec_ParPair_length_de
import Theorems.hex_e4.hex_5d.Thm_GlobalTheory_ArchRec_ParPair_mem_al
import Theorems.hex_f0.hex_a8.Thm_GlobalTheory_ArchRec_ParPair_mem_de
import Theorems.hex_6b.hex_23.Thm_GlobalTheory_ArchRec_ParPair_num_bound
import Theorems.hex_40.hex_ea.Thm_GlobalTheory_ArchRec_ParPair_parDef_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
namespace GlobalTheory.ArchRec.ParPair
section HC
variable {R : Ranks} (h : HCParam R)
variable (i : Fin R.m)
theorem hypA : HypA R.t (al h i) [] [] (de h i) := by
  have hk := R.m_add_three_le_k
  have ht : (0 : ℚ) < ((R.t : ℚ) + 3) / 2 := by positivity
  have hp : ∀ x ∈ al h i, 0 < x := fun x hx => ht.trans_le (al_far h i hx)
  have hn : ∀ x ∈ de h i, x < 0 := fun x hx => neg_pos.1 (ht.trans_le (de_far h i hx))
  refine ⟨R.t_odd.pos, by rw [length_al]; omega, al_pairwise h i, List.Pairwise.nil, List.Pairwise.nil,
    de_pairwise h i, ?_, ?_, ?_, ?_, fun x hx => le_trans (by linarith) (far h i hx)⟩
  · simp only [List.append_nil]
    exact List.nodup_append.2 ⟨(al_pairwise h i).imp ne_of_gt, (de_pairwise h i).imp ne_of_gt,
      fun a ha b hb => ((hn b hb).trans (hp a ha)).ne'⟩
  · simpa using hp
  · simpa using hn
  · intro x hx
    simp only [List.append_nil, List.mem_append, mem_al, mem_de] at hx
    obtain ⟨n, rfl⟩ : ∃ n, lamAt h n + h.e i = x := by
      rcases hx with ⟨n, -, hx⟩ | ⟨n, -, hx⟩ <;> exact ⟨_, hx⟩
    obtain ⟨z, hz⟩ := lamAt_int h n
    obtain ⟨e, he⟩ := h.e_int i
    obtain ⟨s, hs⟩ := R.t_odd
    refine ⟨z + e - s - 1, ?_⟩
    rw [hz, he, hs]
    push_cast
    ring
end HC
end GlobalTheory.ArchRec.ParPair
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
namespace GlobalTheory.ArchRec.ParPair
section HC
variable {R : Ranks} (h : HCParam R)
variable (i : Fin R.m)
theorem hypG {N : ℕ} (hN : R.rankX' + 1 ≤ N)
    (hg : ∀ hi : i.1 + 1 < R.m, (R.t : ℚ) + 2 * (N : ℚ) ^ 3 + 1 ≤ h.b ⟨i.1 + 1, hi⟩ - h.b i) :
    HypG R.t (al h i) [] [] (de h i) := by
  have G := gapGe h i hg
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have hi := i.2
  have ht := R.rank_add_five_le
  unfold Ranks.rankX' Ranks.r at hN
  have h1 : 1 * R.t ≤ R.m * R.t := Nat.mul_le_mul_right _ (by omega)
  have h2 : R.m * 8 ≤ R.m * R.t := Nat.mul_le_mul_left _ (by omega)
  have ht0 : (0 : ℝ) ≤ R.t := by positivity
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hl1 := length_al h i
  have hl2 := length_de h i
  refine ⟨fun a b hab => lt_of_lt_of_le ?_ (G a b hab), ?_, fun a b hab => le_trans ?_ (G a b hab)⟩
  · have : (((al h i).length + ([] : List ℚ).length + ([] : List ℚ).length + (de h i).length + R.t : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by simp only [List.length_nil]; omega)
    have h3 := pow_le_pow_left₀ (by positivity) this 3
    refine h3.trans_lt ?_
    push_cast
    linarith
  · rintro (a | a) (b | b) hab
    · exact absurd (by simp [sameBlock]) hab
    · exact absurd b.2 (by simp)
    · exact absurd a.2 (by simp)
    · exact absurd a.2 (by simp)
  · refine (num_bound (m := R.m) (N := N) (by simp only [List.length_nil]; omega)
      ((min_le_right _ _).trans (by simp only [List.length_nil]; omega)) (by omega)).trans ?_
    push_cast
    linarith
end HC
end GlobalTheory.ArchRec.ParPair
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
namespace GlobalTheory.ArchRec.ParPair
theorem centred_pair : ∀ (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau), ∃ al de : List ℚ, Centred D al [] [] de ∧
    parHol D i τ = signed (al ++ []) ([] ++ de) (-(D.hc τ).e i) ∧
    parDef D i τ = signed (al ++ block D.R.t ++ de) ([] ++ []) (-(D.hc τ).e i - 1 / 2) := by
  intro D i τ
  refine ⟨al (D.hc τ) i, de (D.hc τ) i, ⟨hypA _ i, fun x hx => far _ i hx, ?_⟩, ?_, parDef_eq D i τ⟩
  · rintro ⟨N, hN, hg⟩
    exact hypG _ i hN (hg τ i)
  · have hs : (Wc D i).sig (tauE D τ) = D.R.sigW ((i : ℕ) + 1) :=
      D.sp.W_sigval _ (Nat.le_add_left _ _) i.2 _
    exact holPar_eq (D.hc τ) i (by rw [hs]; simp [Ranks.sigW]) (by rw [hs]; rfl)
end GlobalTheory.ArchRec.ParPair
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau), ∃ al de : List ℚ, Centred D al [] [] de ∧ parHol D i τ = signed (al ++ []) ([] ++ de) (-(D.hc τ).e i) ∧ parDef D i τ = signed (al ++ block D.R.t ++ de) ([] ++ []) (-(D.hc τ).e i - 1 / 2) := by
  first | exact @GlobalTheory.ArchRec.ParPair.centred_pair | exact GlobalTheory.ArchRec.ParPair.centred_pair | (intros; apply GlobalTheory.ArchRec.ParPair.centred_pair <;> assumption)
