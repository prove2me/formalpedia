-- Prove2me | solution 1 for CompanionTheory.L3H.eig_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:19:46.671984+00:00
-- url     : https://prove2.me/submissions/557f2f11-d93c-418d-8962-86e8b100705a

import Definitions.hex_96.hex_0b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_IntegralOfModule
import Definitions.hex_c8.hex_b2.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_InvMemRl
import Theorems.hex_de.hex_ea.Thm_CompanionTheory_L3H_ent_mul
import Theorems.hex_1a.hex_2c.Thm_CompanionTheory_L3H_mat_mem
import Theorems.hex_31.hex_69.Thm_CompanionTheory_L3H_gq_ent
import Theorems.hex_9f.hex_da.Thm_CompanionTheory_L3H_M0_fg
import Theorems.hex_ec.hex_33.Thm_CompanionTheory_L3H_key_M0
import Theorems.hex_80.hex_68.Thm_CompanionTheory_HeckeA_apply_fg
import Theorems.hex_c3.hex_85.Thm_CompanionTheory_HeckeA_exists_sum
import Theorems.hex_91.hex_3e.Thm_CompanionTheory_L3H_comm_KL
import Theorems.hex_5e.hex_27.Thm_CompanionTheory_L3H_dosetInd_mem
import Theorems.hex_4c.hex_ca.Thm_CompanionTheory_Split_ALint_le_Sl
import Theorems.hex_68.hex_d4.Thm_CompanionTheory_Split_emb_triv
import Theorems.hex_06.hex_74.Thm_CompanionTheory_Split_ent_mem_Sl
import Theorems.hex_a5.hex_58.Thm_CompanionTheory_Split_exists_den_fin
import Theorems.hex_be.hex_84.Thm_CompanionTheory_Split_reps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.UG Formalism.L2 CompanionTheory.Split CompanionTheory.HeckeA
noncomputable section
open CompanionTheory CompanionTheory.L3H
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
local notation3 "L⁺" => maximalRealSubfield L
variable {ρ : Representation ℂ (GQ L n) W} {J : Subgroup (Formalism.AUTREP.GAf L n)} {χ : J →* ℂˣ}
  {B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))} {s : SplitPlace L}
namespace CompanionTheory.L3H
theorem _root_.solution (alg : Formalism.AUTREP.IsAlgWeight L n ρ) (hJ : NG.HypOutside J χ B) (hs : s.v ∉ B) {l : ℕ} [hl' : Fact l.Prime]
    (hsl : ¬ s.Above l) (d : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) {f : Formalism.AUTREP.GAf L n → W}
    (hf : f ∈ NG.TypeSp ρ J χ) (hf0 : f ≠ 0) (ν : ℂ)
    (hν : op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f = ν • f) : IsIntegral (Rl l) ν := by
  have hl := hl'.out
  letI : Module (Rl l) W := Module.compHom W (algebraMap (Rl l) ℂ)
  haveI : IsScalarTower (Rl l) ℂ W := ⟨fun r c w => by
    show (r • c) • w = algebraMap (Rl l) ℂ r • (c • w)
    rw [Algebra.smul_def r c, mul_smul]⟩
  haveI : IsNoetherianRing (Rl l) :=
    IsLocalization.isNoetherianRing (Ideal.span {(l : ℤ)}).primeCompl _ inferInstance
  obtain ⟨g0, hg0⟩ : ∃ g0, f g0 ≠ 0 := not_forall.1 fun h => hf0 (funext h)
  set Y : Set (GA L n) := {y | ∀ i j, ent y i j ∈ Sl L hl} with hYdef
  have hY1 : (1 : GA L n) ∈ Y := fun i j => ALint_le_Sl hl ((Umax L n).one_mem i j)
  have hYm : ∀ y ∈ Y, ∀ h, y * emb s n h ∈ Y := fun y hy h i j => by
    rw [ent_mul]
    exact mat_mem hy (ent_mem_Sl s hl hsl (emb_triv s h)) i j
  set N : Submodule (Rl l) W := Submodule.span _ ((fun y => f (g0 * y)) '' Y) with hNdef
  obtain ⟨S, hS⟩ := exists_sum (W := W) (emb s n) (comm_KL s) (dosetInd_mem s d)
  refine isIntegral_of_smul_mem_submodule N (fun h => hg0 ?_) ?_ ν fun w hw => ?_
  · have : f (g0 * 1) ∈ N := Submodule.subset_span ⟨1, hY1, rfl⟩
    rwa [h, Submodule.mem_bot, mul_one] at this
  ·
    obtain ⟨N', hN'0, hN'⟩ := hf.1.2
    obtain ⟨T, hT, hrep⟩ := reps (L := L) (n := n) (Nat.pos_iff_ne_zero.1 hN'0)
    haveI : Finite T := hT
    obtain ⟨c, hc0, hc⟩ := exists_den_fin ((hT.image (·⁻¹)).insert g0)
    obtain ⟨-, ι0, hι0, hdec, b, P, hP⟩ := alg
    choose Nt hNt hNt' using fun t : T => apply_fg (R := Rl l) b P (M0_fg (L := L) l c) (f t)
    refine Submodule.FG.of_le (Submodule.fg_iSup _ hNt) (Submodule.span_le.2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ, t, ht, κ, hκ, e⟩ := hrep (g0 * y)
    obtain ⟨γ₀, hγ₀⟩ := gq_ent hγ
    have hfe : f (g0 * y) = ρ ⟨γ, hγ⟩ (f t) := by rw [e, hN' κ hκ, hf.1.1 ⟨γ, hγ⟩ t]
    show f (g0 * y) ∈ _
    rw [hfe]
    refine Submodule.mem_iSup_of_mem (⟨t, ht⟩ : T) (hNt' _ (ρ ⟨γ, hγ⟩) (fun p => p.1 (γ₀ p.2.1 p.2.2)) (fun p => ?_)
      (hP ⟨γ, hγ⟩ γ₀ (by rw [show ((⟨γ, hγ⟩ : GQ L n) : GA L n) = γ from rfl, hγ₀]; rfl)))

    have hγe : γ = g0 * y * κ⁻¹ * t⁻¹ := by rw [← mul_inv_eq_iff_eq_mul.2 e.symm]; group
    have hκU : κ⁻¹ ∈ Umax L n := (Umax L n).inv_mem hκ.1
    have hg0c : ∀ i j, (c : AL L) * ent g0 i j ∈ ALint L := hc g0 (Set.mem_insert _ _)
    have htc : ∀ i j, (c : AL L) * ent t⁻¹ i j ∈ ALint L := hc t⁻¹ (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)
    have hmat : ((c : AL L) ^ 2) • ent γ = ((c : AL L) • ent g0) * ent y * ent κ⁻¹ * ((c : AL L) • ent t⁻¹) := by
      rw [hγe, ent_mul, ent_mul, ent_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pow_two]
    have hS' : ((c : AL L) ^ 2) * ent γ p.2.1 p.2.2 ∈ Sl L hl := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) (AL L) => M p.2.1 p.2.2) hmat
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      exact mat_mem (mat_mem (mat_mem (fun i j => ALint_le_Sl hl (by simpa using hg0c i j)) hy)
        (fun i j => ALint_le_Sl hl (hκU i j))) (fun i j => ALint_le_Sl hl (by simpa using htc i j)) _ _
    obtain ⟨m, hm, hmm⟩ := hS'
    refine key_M0 hc0 _ ⟨m, hm, ?_⟩ p.1
    have he : ent γ p.2.1 p.2.2 = γ₀ p.2.1 p.2.2 ⊗ₜ[maximalRealSubfield L] (1 : AFplus L) := by
      show ((γ : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) p.2.1 p.2.2 = _
      rw [hγ₀]
      rfl
    rw [← he]
    convert hmm using 1
    push_cast
    ring
  ·
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [show ν • f (g0 * y) = (ν • f) (g0 * y) from rfl, ← hν, hS]
      refine Submodule.sum_mem _ fun c _ => ?_
      have hmem : f (g0 * y * emb s n c.out) ∈ N :=
        Submodule.subset_span ⟨y * emb s n c.out, hYm y hy _, by rw [mul_assoc]⟩
      unfold dosetInd
      by_cases h : c.out ∈ DoubleCoset.doubleCoset d (KL s n : Set _) (KL s n)
      · rw [Set.indicator_of_mem h, Pi.one_apply, one_smul]
        exact hmem
      · rw [Set.indicator_of_notMem h, zero_smul]
        exact N.zero_mem
    | zero => rw [smul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx =>
      have : ν • r • x = r • ν • x := by
        show ν • (algebraMap (Rl l) ℂ r • x) = algebraMap (Rl l) ℂ r • (ν • x)
        rw [smul_smul, smul_smul, mul_comm]
      rw [this]
      exact N.smul_mem r hx
end CompanionTheory.L3H
