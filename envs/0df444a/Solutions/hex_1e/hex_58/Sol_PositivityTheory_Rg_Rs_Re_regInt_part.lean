-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.Re.regInt_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:49:02.771662+00:00
-- url     : https://prove2.me/submissions/ece03d5b-cb76-4582-8e15-984d0abedfde

import Definitions.hex_84.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_ExhaustionRegularOfResidual
import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_DefiniteBC_nodup_infOfWeight
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_86.hex_44.Thm_GlobalTheory_T_exists_algebraicWeight_of_automorphic_definiteUnitary
import Theorems.hex_20.hex_b9.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_inf
import Theorems.hex_3b.hex_dd.Thm_PositivityTheory_Rg_Rs_Re_infOfWeight_int
import Theorems.hex_a7.hex_78.Thm_PositivityTheory_Rg_Rs_Re_regInt_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.BcSpehProof
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.Re
namespace PositivityTheory.Rg.Rs.Re
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n)
    {π : Submodule ℂ (UA E n → ℂ)} (hπ : IsAutRepU π) {c : ℕ} {N : Fin c → ℕ} {h : ∑ i, N i = n}
    {V : ∀ i, Submodule ℂ (Sm E (N i))} {σ : ∀ i (w : HeightOneSpectrum (𝓞 E)), SmIrr (GL (Fin (N i)) (w.adicCompletion E))}
    {m : Fin c → (E →+* ℂ) → Multiset ℂ} (bc : IsBaseChange π h V σ m) (i : Fin c) (τ : E →+* ℂ) :
    RegInt (V i) τ := by
  obtain ⟨lam, hl⟩ := GlobalTheory.T.exists_algebraicWeight_of_automorphic_definiteUnitary E n hn π hπ τ
  have hle : m i τ ≤ ∑ j, m j τ :=
    Finset.single_le_sum (f := fun j => m j τ) (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)
  rw [bc.weight τ lam hl] at hle
  exact regInt_of_le (bc.inf i τ) hle (nodup_infOfWeight lam) (infOfWeight_int lam)
end PositivityTheory.Rg.Rs.Re
