-- Prove2me | solution 1 for PIW.MassDataColumns.fwd_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:36:18.131867+00:00
-- url     : https://prove2.me/submissions/1a7cdcfb-62f8-448b-886f-82552b557bfe

import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
import Theorems.hex_e5.hex_32.Thm_PIW_MassDataColumns_coord_wj
import Theorems.hex_46.hex_ee.Thm_PIW_MassDataColumns_crd_add
import Theorems.hex_ca.hex_ed.Thm_PIW_MassDataColumns_crd_gLam
import Theorems.hex_b4.hex_31.Thm_PIW_MassDataColumns_inG_add
import Theorems.hex_a6.hex_2f.Thm_PIW_MassDataColumns_kloc_gLam
import Theorems.hex_9a.hex_7d.Thm_PIW_MassDataColumns_span_coord
import Theorems.hex_9c.hex_99.Thm_PIW_MassDataColumns_unipotent_mem_localStabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (hLB : LatBasis X p θ (reindex₂ X p Q))
    (hy1 : ∀ s, ¬ IsW s → ((Q⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *ᵥ
        (pr1 θ (ratV (F := X.B.I.F) (FpX X p) (vecAt (frameOf X u) s)) ∘ (idxEquiv X).symm) =
          (Pi.single s (1 : FpX X p) : Idx D.R.rS D.R.k → FpX X p))
    (hW : WClause X hb u p θ Q) (x : KvH X u p.1) (Bk : Matrix (Fin D.R.k) (Fin D.R.k) (FpX X p))
    (hBint : ∀ a b, Bk a b ∈ p.1.adicCompletionIntegers X.B.I.F)
    (hYc : ∀ v, crd X p θ Q ((Ymat X u p x : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v) =
      hEmb D.R.rS Bk *ᵥ crd X p θ Q v) (i j : Fin D.R.k) (hij : i ≤ j)
    (h : InModP X p X.B.g ((Set.range fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b)) ∪
        (fun j' => PI.FinKW.vecV X.B.I p.1 (X.bw j')) '' {j' | j'.1 < i.1})
      (((((Amat X hb u p)⁻¹ * Ymat X u p x * Amat X hb u p : GL (Fin X.B.I.n) (TpX X p)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) :
    InG X p (Bk j i - if j = i then 1 else 0) := by
  obtain ⟨c, hc⟩ := coord_wj X hb u p θ Q hW x Bk hYc i j
  unfold InModP at h
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 h
  have hK : HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (xuP X hb u p) ∈
      Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := unipotent_mem_localStabilizer X hb u p
  have h1 : InG X p (crd X p θ Q ((Amat X hb u p : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ a) (wI j)) :=
    span_coord X hb u p θ Q hLB hy1 hW i j hij a ha
  have h2 : InG X p (crd X p θ Q ((Amat X hb u p : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ b) (wI j)) :=
    crd_gLam X p θ Q hLB _ (kloc_gLam X p _ hK b hb') (wI j)
  have h3 : InG X p (((gOf p : ℕ) : FpX X p) *
      (∑ j' : Fin D.R.k, Bk j j' * (c (wI j') : FpX X p) - (c (wI j) : FpX X p))) := by
    refine ⟨∑ j' : Fin D.R.k, (⟨Bk j j', hBint j j'⟩ : p.1.adicCompletionIntegers X.B.I.F) * c (wI j') -
      c (wI j), ?_⟩
    push_cast
    rfl
  rw [← hab, Matrix.mulVec_add, crd_add, Pi.add_apply] at hc
  have h4 := inG_add (inG_add h1 h2) h3
  convert h4 using 1
  linear_combination -hc
end PIW.MassDataColumns
