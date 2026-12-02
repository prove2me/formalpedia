-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_of_powMul
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T14:46:25.577308+00:00
-- url     : https://prove2.me/submissions/b8c63f29-4b00-4153-b532-e070c8cad25a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery
import Theorems.hex_4b.hex_d1.Thm_GL2QFT_Circuits_shorDlog_cleanRecovery_error
import Theorems.hex_c3.hex_53.Thm_GL2QFT_Circuits_shorDlog_cleanRecovery_compile
import Theorems.hex_be.hex_64.Thm_GL2QFT_Circuits_shorDlog_boundedError_of_powMul

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL
namespace ShorCleanReductionRL

lemma embed_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (co : Y→Qubits n) (f : X→Y) (ψ : EuclideanSpace ℂ X) :
    embedVec co (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ)))=embedVec (fun x=>co (f x)) ψ := by
  apply WithLp.ofLp_injective
  funext q
  simp only [embedVec,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,permMat,Matrix.of_apply]
  have hfirst : ∀ y : Y,
      (if co y=q then ∑ x, (if y=f x then (1:ℂ) else 0)*ψ x else 0)=
      ∑ x,if co y=q then if y=f x then ψ x else 0 else 0 := by
    intro y
    by_cases h : co y=q <;> simp [h]
  simp_rw [hfirst]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hh : ∀ y : Y,(if co y=q then if y=f x then ψ x else 0 else 0)=
      (if y=f x then if co y=q then ψ x else 0 else 0) := by
    intro y
    split_ifs <;> rfl
  simp_rw [hh]
  simp
end ShorCleanReductionRL
open ShorCleanReductionRL

theorem solution
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hInv : ∀ D, P D → ∀ x : X D, mulInv D (dlogMap D x) = x)
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    UniformlyImplementsOn P cx
      (fun D => appendCode (cx D) (zmodCode (W D) (N D)))
      (fun D => permMat fun x : X D => (x, dlogMap D x)) := by
  obtain ⟨w,c,u,hw,hu,hPrint,hLen,hBad⟩ := shorDlog_boundedError_of_powMul cx N W dlogMap mulInv
    hInj hInv hcx_inj hN hfN hfW hfmX hWbnd hmXbnd hpow
  obtain ⟨C,build,a,hPoly,hBuild,hSize,hAct⟩ := shorDlog_cleanRecovery_compile cx hcx_inj
    hfW hfmX hWbnd hmXbnd w c u hw hu hPrint hLen
  refine ⟨fun D k=>mX D+(W D+w D k),C,build,a,hPoly,hBuild,hSize,?_⟩
  intro D hD k
  refine ⟨by dsimp only; omega,by dsimp only; omega,?_⟩
  intro ψ
  rw [hAct D hD k ψ,embed_perm]
  have he := shorDlog_cleanRecovery_error (cx D) (hcx_inj D hD) (u D k) (hw D hD k).2
    (fun x=>zmodCode (W D) (N D) (dlogMap D x)) ((1/2 : ℝ)^k) (by positivity) (hBad D hD k) ψ
  exact he
