-- Prove2me | solution 1 for GlobalTheory.ThetaConst.exists_isLevWith_geometric
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:37.57009+00:00
-- url     : https://prove2.me/submissions/ef409925-8236-4962-be54-3040a068e1b9

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_40.hex_6c.Thm_GlobalTheory_FullLevel_eq_of_agree
import Theorems.hex_1c.hex_96.Thm_GlobalTheory_FullLevel_exists_descend
import Theorems.hex_79.hex_72.Thm_GlobalTheory_ThetaConst_dvd_EF_sub
import Theorems.hex_a9.hex_bc.Thm_GlobalTheory_ThetaConst_exists_sep
import Theorems.hex_57.hex_e1.Thm_GlobalTheory_ThetaConst_modN_of_dvd
import Theorems.hex_93.hex_32.Thm_GlobalTheory_ThetaConst_modN_of_forall_dvd
import Theorems.hex_ee.hex_53.Thm_GlobalTheory_ThetaConst_smul_modN
import Theorems.hex_70.hex_3b.Thm_GlobalTheory_ThetaConst_zpow_congr
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
theorem solution {k : ℕ} (hk : k ∣ l.M) {K : Type} [Field K] [IsAlgClosed K] (x0 : Sp K ⟶ Xo.X)
    {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ k) : ∃ ev, IsLevWith Xo k ζ x0 ev := by
  have hM : 0 < l.M := by have := l.three_le; omega
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk hM
  haveI : NeZero k := ⟨hk0.ne'⟩
  obtain ⟨β, hβ⟩ := Spec.map_surjective (x0 ≫ Xo.s)
  obtain ⟨-, I, -, -, hI⟩ := Xo.univ.geom K x0 β.hom hβ.symm
  obtain ⟨m, -, hm⟩ := (I.ζ_prim k hk0).eq_pow_of_mem_rootsOfUnity (ξ := ζ) ((mem_rootsOfUnity _ _).2 hζ.pow_eq_one)
  obtain ⟨e, he, hf, he', hf'⟩ := exists_sep l
  set s : 𝓞 E := e + m * (1 - e) with hs
  have hcong : ∀ a b, Dw.ModN k (a - b) → I.ev k a = I.ev k b := fun a b hab => by
    rw [← sub_add_cancel a b, I.add, (I.ker k hk0 _).2 hab, _root_.one_mul]
  have hss : ∀ b : Dw.La, Dw.ModN k ((H.bar s * s) • b - m • b) := fun b => by
    obtain ⟨x, hx⟩ := modN_of_dvd hk (smul_modN he' (Submodule.smul_mem_smul he (Submodule.mem_top (x := b))))
    obtain ⟨y, hy⟩ := modN_of_dvd hk (smul_modN hf (Submodule.smul_mem_smul hf' (Submodule.mem_top (x := b))))
    refine ⟨(1 - m : 𝓞 E) • x + (m * m - m : 𝓞 E) • y, ?_⟩
    rw [smul_add, smul_comm k, smul_comm k, ← hx, ← hy, ← Nat.cast_smul_eq_nsmul (𝓞 E), hs]
    simp only [map_add, map_mul, map_sub, map_one, map_natCast]
    module
  have hEF : ∀ a b : Dw.La, I.ζ k ^ Dw.EF (s • a) (s • b) = ζ ^ Dw.EF a b := fun a b => by
    rw [Dw.adj, ← mul_smul, zpow_congr (I.ζ_prim k hk0).pow_eq_one
      (dvd_EF_sub (a := a) (a' := a) ⟨0, by simp⟩ (hss b)), map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, hm]
  obtain ⟨ev, hev, h⟩ := FullLevel.exists_descend Xo k x0 (fun a => I.ev k (s • a))
    (fun a b => by rw [smul_add, I.add]) (fun o a => by rw [smul_comm]; exact I.lin k _ _)
    (fun a => (I.ker k hk0 _).2 ⟨s • a, smul_comm _ _ _⟩) fun K' _ χ a b hab => by
      have h1 : I.ev k (s • a) = I.ev k (s • b) :=
        FullLevel.eq_of_agree Xo GlobalTheory.firstFiveLaws.1 hk0 χ (fun e he => isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at he)
          ((I.onto k hk0 _).2 ⟨_, rfl⟩) ((I.onto k hk0 _).2 ⟨_, rfl⟩) hab
      have h2 : I.ev k (s • a) = I.ev k (s • (a - b)) * I.ev k (s • b) := by rw [← I.add, ← smul_add, sub_add_cancel]
      rw [h2, mul_eq_right, I.ker k hk0] at h1
      refine modN_of_forall_dvd hk0 fun y => ?_
      rw [← hζ.zpow_eq_one_iff_dvd, ← hEF, zpow_congr (I.ζ_prim k hk0).pow_eq_one
        (dvd_EF_sub (a' := 0) (b := s • y) (b' := s • y) (by rwa [sub_zero]) ⟨0, by simp⟩)]
      simp
  refine ⟨ev, hev, fun a ha => ?_, fun a b => ?_⟩
  · obtain ⟨x, hx⟩ := modN_of_dvd hk (smul_modN hf ha)
    have h1 : I.ev k (s • a) = I.ev k a := hcong _ _ ⟨(m - 1 : 𝓞 E) • x, by rw [smul_comm k, ← hx, hs]; module⟩
    have h2 := I.tower k (l.M / k) hk0 (Nat.div_pos (Nat.le_of_dvd hM hk) hk0) a
    rw [Nat.mul_div_cancel' hk] at h2
    rw [h, h1, ← h2, ← hI a ha]
    rfl
  · rw [h, h, ← hEF]
    exact I.isom k hk0 _ _
