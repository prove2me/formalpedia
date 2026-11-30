-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankBounds.u2rank_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:28.488002+00:00
-- url     : https://prove2.me/submissions/a594b25d-fed9-4bd5-8802-c5cfc9b75538

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
import Theorems.hex_3c.hex_91.Thm_Formalism_MainNotions_N_Ln34_RankBounds_rank_inv_le_lt
import Theorems.hex_fb.hex_8a.Thm_Formalism_MainNotions_N_Ln34_RankBounds_Fl_zero
import Theorems.hex_6f.hex_76.Thm_Formalism_MainNotions_N_Ln34_RankBounds_Fl_mono
import Theorems.hex_d4.hex_10.Thm_Formalism_MainNotions_N_Ln34_RankBounds_Fl_gamma
import Theorems.hex_9e.hex_51.Thm_Formalism_MainNotions_N_Ln34_RankBounds_piNL_gamma
import Theorems.hex_9c.hex_59.Thm_Formalism_MainNotions_N_Ln34_RankBounds_Fl_last
import Theorems.hex_1c.hex_fe.Thm_Formalism_MainNotions_N_Ln34_RankBounds_Fl_gr_rank
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)
variable {W T π' c}
variable (S : Submodule O (LcQ W T π' c))
variable [IsDomain O]
namespace Formalism.MainNotions.N.Ln34.RankBounds
theorem _root_.solution [IsNoetherianRing O] (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (Eπ : LetA O n) (h' M : ℕ)
    (hML : ModelL W T Pt π' Eπ h' M c) (hR : SecondPropositionRingInput W π' Eπ h' c)
    (hfin : Module.Finite O (LcQ W T π' c)) : SecondRankCount W T Pt π' Eπ h' c := by
  intro S
  obtain ⟨_, hEu, ⟨g, hgΔ, hgπ⟩, ν, _, hν, N, f, cc, hfΔ, hprod, hdiv, hγc, hcount⟩ := hR
  have hK := piNL_gamma Pt Eπ h' M hML hgΔ hgπ
  have hr := rank_inv_le_lt (γLA W T π' c) (piNL W T Pt π' Eπ h' c 1) hK N (Fl S Eπ h' f) cc
    (fun k _ => Fl_mono S Eπ h' f k (hfΔ k)) (fun k hk => Fl_gamma S Eπ h' f cc ν hν k (hγc k hk))
    (Fl_last S Pt Eπ h' M hML hEu N f hprod)
  rw [Fl_zero] at hr
  have hb : (∑ k ∈ Finset.range N, (if cc k = 1 then
      Module.rank O (Formalism.MainNotions.N.Ln34.RankInverseBounds.Gr (Fl S Eπ h' f k) (Fl S Eπ h' f (k + 1))) else 0)) ≤
      (((finrank K₀ K + 1 : ℕ) : Cardinal) * Module.rank O S) := by
    calc _ ≤ ∑ k ∈ Finset.range N, (if cc k = 1 then Module.rank O S else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          split_ifs
          · exact Fl_gr_rank S Eπ h' f hEu k (hdiv k (Finset.mem_range.mp hk))
          · exact le_rfl
      _ = (((Finset.range N).filter fun k => cc k = 1).card : Cardinal) * Module.rank O S := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have : IsNoetherian O (LcQ W T π' c) := inferInstance
  have : Module.Finite O ↥S := Module.Finite.of_injective S.subtype Subtype.val_injective
  have hle : Module.rank O (IIrest W T Pt π' Eπ h' c S) ≤ (((finrank K₀ K + 1) * finrank O ↥S : ℕ) : Cardinal) := by
    rw [Nat.cast_mul, Module.finrank_eq_rank]
    exact hr.trans hb
  unfold Module.finrank
  calc Cardinal.toNat (Module.rank O (IIrest W T Pt π' Eπ h' c S))
      ≤ Cardinal.toNat ((((finrank K₀ K + 1) * finrank O ↥S : ℕ) : Cardinal)) :=
        Cardinal.toNat_le_toNat hle (Cardinal.natCast_lt_aleph0)
    _ = _ := by rw [Cardinal.toNat_natCast]; rfl
end Formalism.MainNotions.N.Ln34.RankBounds
