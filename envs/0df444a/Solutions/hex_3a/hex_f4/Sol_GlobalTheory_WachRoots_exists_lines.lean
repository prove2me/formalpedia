-- Prove2me | solution 1 for GlobalTheory.WachRoots.exists_lines
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:05:54.321528+00:00
-- url     : https://prove2.me/submissions/fed41a7b-5f22-484c-9eb2-5f9ad2c4ac95

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_70.hex_54.Thm_GlobalTheory_Cmp_JumpDict_filV_sep
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_8d.hex_3e.Thm_GlobalTheory_Per_DdREqDcris_FildR_eq
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_Per_DdREqDcris_map_Dcris_eq
import Theorems.hex_15.hex_c6.Thm_GlobalTheory_Per_FilCount_filV_antitone
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_Per_FilCount_filV_exhaustive
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_Per_FilLetUnram_toDR_FilLet
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_f6.hex_87.Thm_GlobalTheory_Per_Sen_adapted_basis_jumps
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_Per_TiedDdR_ddR_finrank_le
import Theorems.hex_41.hex_43.Thm_GlobalTheory_SenLines_AllRoots_exists_isPt
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_SenLines_SplitFil_spanIsLines_of_graded
import Theorems.hex_ba.hex_4e.Thm_GlobalTheory_WachRoots_exists_perm_of_map_eq
import Theorems.hex_31.hex_c1.Thm_GlobalTheory_WachRoots_toDR_Dlet_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open GlobalTheory.AdmLoc
set_option maxHeartbeats 1000000
theorem solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P}
    {E : LocFon l P AI H} {C : LocCmpT l P AI H E} (hT : LocTied l P AI)
    (h4 : GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.LatticeAtLevels l P AI H E C) {K LL : FinExt l} (hA : CaseA K LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) {n : ℕ} (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ)
    (hc : CrysWith (P.PD K) (H.W K 1 LL hA.2.2).emb T.ρ fun i => Finset.univ.val.map (U i))
    (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1) (hζ : IsPrimitiveRoot ζ l) :
    ∃ d : Fin n → T.V ⊗[ℚ_[l]] P.R.BdR, LinearIndependent ↥LL.1 d ∧
      SpanIsLines ((H.W K 1 LL hA.2.2).levN T i ζ) (U i) d ↥LL.1 ∧
      phiNlev (H.W K 1 LL hA.2.2) T i ζ = shiftSer 0 (Submodule.span ↥LL.1 (Set.range d)) := by
  obtain ⟨τ, hpt⟩ := AllRoots.exists_isPt H hA.2.2 i ζ (by rwa [pow_one])
  have hbij : Function.Bijective (algebraMap ↥(K0 K) ↥K.1) :=
    ⟨(algebraMap ↥(K0 K) ↥K.1).injective, fun x => ⟨⟨x.1, x.2, hA.1 x.2⟩, rfl⟩⟩
  have hτ : (resEmb hA.2.2 τ).comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) =
      (H.W K 1 LL hA.2.2).emb i := AlgHom.ext fun x => hpt.1 x _ rfl
  let e : ↥(K0 K) ≃ₐ[ℚ_[l]] ↥K.1 := AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) hbij
  have hcard : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = Module.finrank ℚ_[l] ↥K.1 := by
    rw [← Nat.card_congr (e.arrowCongr AlgEquiv.refl), ← Nat.card_eq_of_bijective _ (H.W K 1 LL hA.2.2).emb_bij,
      Nat.card_zmod, e.toLinearEquiv.finrank_eq]
  obtain ⟨hdr, hspan⟩ := GlobalTheory.Per.CrisDR.isDR_of_isCrys l P AI hT K LL T.V T.ρ hc.1
  have hfil := GlobalTheory.Per.DdREqDcris.FildR_eq (P.PD K) T.ρ hbij.2
    (GlobalTheory.Per.DdREqDcris.map_Dcris_eq (P.PD K) T.ρ hbij.2 hspan) (resEmb hA.2.2 τ)
  rw [hτ] at hfil
  have hr := (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l P AI hT K LL T.V T.ρ).2 hcard hdr
    (resEmb hA.2.2 τ)
  have := (GlobalTheory.Per.TiedDdR.ddR_finrank_le l P AI hT K LL T.V T.ρ).1
  have : FiniteDimensional ↥LL.1 ↥(DdRE (P.PD K) T.ρ (resEmb hA.2.2 τ)) :=
    Submodule.finiteDimensional_of_le (S₂ := DdR (P.PD K) T.ρ) inf_le_left
  have hexh : ∀ x ∈ DdRE (P.PD K) T.ρ (resEmb hA.2.2 τ), ∃ a, x ∈ FildR (P.PD K) T.ρ (resEmb hA.2.2 τ) a :=
    fun x hx => (GlobalTheory.Per.FilCount.filV_exhaustive (P.PD K) (LL := ↥LL.1) x).imp fun a ha => ⟨hx, ha⟩
  obtain ⟨u, d, hu, hd, hs⟩ := GlobalTheory.Per.Sen.adapted_basis_jumps (DdRE (P.PD K) T.ρ (resEmb hA.2.2 τ))
    (FildR (P.PD K) T.ρ (resEmb hA.2.2 τ)) (Finset.univ.val.map (U i)) _ hr
    (fun a b hab => inf_le_inf_left _ (GlobalTheory.Per.FilCount.filV_antitone (P.PD K) hab)) (fun a => inf_le_left) hexh
    (fun x hx => GlobalTheory.Cmp.JumpDict.filV_sep (P.PD K) (LL := ↥LL.1) x fun a => (hx a).2)
    (hc.2 i _ fun x => congrArg (fun f => f x) hτ)
  have hn : Module.finrank ↥LL.1 T.V = n := by simpa using congrArg Multiset.card hu
  subst hn
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq hu.symm
  have hs' : ∀ a, FildR (P.PD K) T.ρ (resEmb hA.2.2 τ) a =
      Submodule.span ↥LL.1 ((d ∘ σ) '' {k | a ≤ U i k}) := fun a => by
    rw [hs a, Set.image_comp]
    congr 2
    ext k
    constructor
    · intro hk
      exact ⟨σ.symm k, by simpa [← hσ] using hk, σ.apply_symm_apply k⟩
    · rintro ⟨k', hk', rfl⟩
      simpa [hσ] using hk'
  have hF := fun a => GlobalTheory.Per.FilLetUnram.toDR_FilLet (H.W K 1 LL hA.2.2) T i _ a hbij.2 hτ (hfil a)
  have h5 := (h4 K 1 LL hA.2.2 T hc.1 i ζ).2.1 τ hpt
  refine ⟨d ∘ σ, hd.comp _ σ.injective, SplitFil.spanIsLines_of_graded _ _ _ _
    ((H.W K 1 LL hA.2.2).levN_supp T i ζ) hs' (h5.2.trans (congrArg _ (funext hF))), h5.1.trans (congrArg _ ?_)⟩
  exact toDR_Dlet_eq (H.W K 1 LL hA.2.2) T i _ hbij.2 hτ hF _ _ hs'
