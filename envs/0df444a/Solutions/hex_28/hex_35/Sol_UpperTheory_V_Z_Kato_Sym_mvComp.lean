-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.mvComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:46.402851+00:00
-- url     : https://prove2.me/submissions/0083bf4a-ef85-4f30-aec1-6dc909769850

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_1a.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_KaB
import Definitions.hex_4e.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ComapLtOne
import Definitions.hex_89.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_DifB
import Definitions.hex_6d.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvComp
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_b3.hex_ae.Thm_UpperTheory_V_Z_Kato_Sym_difB
import Theorems.hex_75.hex_8f.Thm_UpperTheory_V_Z_Kato_Sym_kaB
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
import Theorems.hex_15.hex_07.Thm_UpperTheory_V_Z_Kato_Sym_mvPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


section
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
namespace UpperTheory.V.Z.Kato.Sym
private theorem ka_pow {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (m : ℕ) (hm : 0 < m)
    (θ : Kb X) (u : X.K) (hu : u ≠ 0) (hθ : θ ^ m = io X u) (h : RingAut (Kb X)) (hh : InD X h) (n : ℕ) :
    ka X m (θ ^ n) h = (n : ZMod m) * ka X m θ h := by
  obtain ⟨-, -, hlg, -, -, -, -⟩ := lgB Ω ε X m hm
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, ka, map_one]
    exact hlg 1 1 0 one_ne_zero (by simp)
  | succ k ih =>
    have hk : (θ ^ k) ^ m = io X (u ^ k) := by
      rw [← pow_mul, mul_comm, pow_mul, hθ, map_pow]
    rw [pow_succ, (kaB Ω ε X m hm (θ ^ k) (u ^ k) (pow_ne_zero _ hu) hk).2.2.2.2.2 θ u hu hθ h hh, ih]
    push_cast
    ring
end UpperTheory.V.Z.Kato.Sym
end
end

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution : MvComp := by
  intro Ω _ _ _ ε X m hm τ τ' s s' hadm hadm' u v P Q R hP hQ hR f f' hf hf'
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨σ, hσ, θ, hθ, hkθ⟩ := hf
  obtain ⟨σ', hσ', θ', hθ', hkθ'⟩ := hf'
  obtain ⟨-, -, -, -, -, -, hcyc⟩ := lgB Ω ε X m hm
  have f0 : (f : X.K) ≠ 0 := f.ne_zero
  have τf0 : τ' (f : X.K) ≠ 0 := by simpa using f0
  have r1 : (σ' θ) ^ m = io X (τ' (f : X.K)) := by
    rw [← map_pow, hθ, hσ']
  have hPτ := mvPt Ω ε X m hm τ s hadm σ hσ u v P hP
  have hA' := mvPt Ω ε X m hm τ' s' hadm' σ' hσ' (τ u) (τ v) _ hPτ
  have hB' := mvPt Ω ε X m hm τ' s' hadm' σ' hσ' (τ u) (τ v) Q hQ
  have D1 := difB Ω ε X m hm (τ u) (τ v) _ Q hPτ hQ
  have D2 := difB Ω ε X m hm (τ' (τ u)) (τ' (τ v)) _ _ hA' hB'
  have KB := kaB Ω ε X m hm θ f f0 hθ
  set k := (cyc m s').val with hkdef
  have KP := kaB Ω ε X m hm ((σ' θ) ^ k) (τ' (f : X.K) ^ k) (pow_ne_zero _ τf0)
    (by rw [← pow_mul, mul_comm, pow_mul, r1, map_pow])
  have hA : Pt.mv (σ' * σ) (cyc m (s' * s)) P = Pt.mv σ' (cyc m s') (Pt.mv σ (cyc m s) P) := by
    rw [(hcyc s' s).1]
    simp only [Pt.mv]
    congr 1
    funext h
    rw [show σ⁻¹ * (σ'⁻¹ * h * σ') * σ = (σ' * σ)⁻¹ * h * (σ' * σ) by group]
    ring
  refine ⟨σ' * σ, fun x => ?_, (σ' θ) ^ k * θ', ?_, fun h hh => ?_⟩
  · show σ' (σ (io X x)) = io X (τ' (τ x))
    rw [hσ x, hσ']
  · simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow, ← hθ']
    rw [← pow_mul, mul_comm k m, pow_mul, r1]
    rfl
  · obtain ⟨hin, hconj⟩ := KB.2.2.2.2.1 σ' τ' s' hadm' hσ' h hh
    rw [KP.2.2.2.2.2 θ' f' f'.ne_zero hθ' h hh, ka_pow X m hm (σ' θ) (τ' (f : X.K)) τf0 r1 h hh k,
      hconj, hkθ _ hin, hkθ' h hh, hA, D2.2.2.2.1 R hR h hh, D1.2.2.2.2.2.2 τ' s' hadm' σ' hσ' h hh,
      hkdef, ZMod.natCast_zmod_val]
    ring
end UpperTheory.V.Z.Kato.Sym
