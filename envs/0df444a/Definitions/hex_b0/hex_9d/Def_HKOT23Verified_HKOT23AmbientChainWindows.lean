-- Prove2me | Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
-- name    : HKOT23Verified_HKOT23AmbientChainWindows
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:28.880097+00:00
-- url     : https://prove2.me/theorems/b09da87b-0303-5ee1-ad95-4421c76f09c7
-- statement:
--   For a fixed chain with $N$ edges indexed by $\operatorname{Fin}(N)$, define the prefix edge set $S_n=\{j:j<n\}$ for every $n\in\mathbb N$, with truncation to the available edges. For $\ell\in\mathbb N$ and $i\in\operatorname{Fin}(N)$, define
--   $$T_i=\begin{cases}\{j:j<i+1\},&i<2\ell,\\\{j:j\le i\text{ and }i<j+\ell\},&i\ge2\ell.\end{cases}$$
--   Thus an early index uses the complete prefix through edge $i$, and a later index uses the backward window of $\ell$ edges ending at $i$. For $\ell=0$ the second set is empty.
--
--   Given continuous complex-linear operators $P_j$ on one finite-dimensional complex inner-product space $E$, define the ambient prefix ground operator as the orthogonal projection onto $\bigcap_{j\in S_n}\ker(P_j-I)$ and the ambient window ground operator as the projection onto $\bigcap_{j\in T_i}\ker(P_j-I)$. Both act on the original $E$. These definitions fix the boundary and indexing conventions for localization; they supply no quantitative mixing or gap estimate.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23AmbientChainWindows.lean, lines 8–21 and 56–63 (source module Solutions.HKOT23AmbientChainWindows). Local boundary-aware window definitions supporting the Nachtergaele martingale argument used in BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- The first n edges of a fixed N-edge chain, including n=0. -/
def prefixEdgeSet (N n : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j.val < n)



/-- At the left boundary use the complete short prefix. Afterwards use
ell consecutive interactions. Every such region has at most 2ell edges. -/
def martingaleEdgeSet (N ell : ℕ) (i : Fin N) : Finset (Fin N) :=
  if i.val < 2*ell then prefixEdgeSet N (i.val+1) else backwardWindow N ell i







variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def ambientPrefixGround (P : Fin N → E →L[ℂ] E) (n : ℕ) : E →L[ℂ] E :=
  edgeGroundProjection P (prefixEdgeSet N n)

noncomputable def ambientWindowGround (P : Fin N → E →L[ℂ] E) (ell : ℕ)
    (i : Fin N) : E →L[ℂ] E := edgeGroundProjection P (martingaleEdgeSet N ell i)









end HKOT23.BHH

end


