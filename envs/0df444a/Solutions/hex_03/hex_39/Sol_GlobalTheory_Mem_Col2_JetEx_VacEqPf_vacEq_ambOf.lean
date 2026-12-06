-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetEx.VacEqPf.vacEq_ambOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:47:19.010052+00:00
-- url     : https://prove2.me/submissions/081c7665-c670-4a82-9710-327c3ca1894b

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Theorems.hex_2a.hex_eb.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_sd_lat
import Theorems.hex_6b.hex_e8.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_smulLat_matOf
import Theorems.hex_cc.hex_04.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_symm_single
import Theorems.hex_a7.hex_14.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_matOf_unitary
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)
namespace GlobalTheory.Mem.Col2.JetEx.VacEqPf
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), s.Ok → B.EqP χ → Even a → Even b → VacEq (ambOf s B χ cD) a b := by
  intro D X s cc δ B χ cD a b hok hE ha hb γ γ' N N' hN hN' z
  letI := D.host.cmStar
  have h := hE.1 a b ⟨s.lat N, sd_lat s hok hN⟩ ⟨s.lat N', sd_lat s hok hN'⟩ ha hb
    ⟨matOf s γ.1, matOf_unitary s hok γ⟩ ⟨matOf s γ'.1, matOf_unitary s hok γ'⟩
  have h1 := smulLat_matOf s γ.1 N
  have h2 := smulLat_matOf s γ'.1 N'
  show B.eNat χ a b (s.lat (gmap γ.1 N)) (s.lat (gmap γ'.1 N')) (fun τ => z (s.iT.symm τ)) =
    B.eNat χ a b (s.lat N) (s.lat N') (fun τ => (ambOf s B χ cD : Amb X).pullV a b γ.1 γ'.1 z (s.iT.symm τ))
  rw [← h1, ← h2]
  refine (congrFun h _).symm.trans ?_
  show B.eNat χ a b (s.lat N) (s.lat N') _ = _
  congr 1
  funext τ i j
  show ∑ l, (∑ k, star (TaylorLogMetric.embT D τ (s.iE (γ'.1 (Pi.single i 1) k))) * z (s.iT.symm τ) k l) * TaylorLogMetric.embT D τ (s.iE (γ.1 (Pi.single j 1) l)) =
    ∑ k : Fin b, ∑ l : Fin a, s.σ₀ (X.emb (s.iT.symm τ) (γ'.1.symm (Pi.single k 1) i)) * z (s.iT.symm τ) k l *
      s.σ₀ (X.emb (s.iT.symm τ) (γ.1 (Pi.single j 1) l))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hok.1, hok.1, Equiv.apply_symm_apply, symm_single, hok.2,
    show ∀ x, TaylorLogMetric.embT D τ (D.host.conj x) = starRingEnd ℂ (TaylorLogMetric.embT D τ x) from
      D.host.conjE_apply (TaylorLogMetric.embT D τ)]
  rfl
end GlobalTheory.Mem.Col2.JetEx.VacEqPf
