-- Prove2me | Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
-- name    : OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T15:41:11.784661+00:00
-- url     : https://prove2.me/theorems/f0d473b3-f0e4-4a8e-9b6d-6a387b5243cc
-- title:
--   Matching events for codeword windows
-- statement:
--   These notions belong to a formal proof that edit distance on binary words is far from $\ell_1$: for some $c>0$ and all large $d$ there are sets of equal-length binary words of length at most $d$ whose least $\ell_1$ distortion under edit distance is at least $\exp\bigl(c\sqrt{\log d\,\log\log d}\bigr)$. Words over a large alphabet are built recursively along a finite tree, with states in a product of cyclic groups. A Fourier argument shows that every $1$-Lipschitz map into $\ell_1$ moves a fixed translation little on average, while longest-common-subsequence estimates keep that translation far in edit distance. A random binary block code transfers the bound to binary words. A codebook assigns to each of $K$ labels a binary block of length $P$; windows are contiguous ranges of positions inside a block.
--
--   1. **Increasing positions.** Strictly increasing maps $\{1..s\}\to\{1..a\}$, equivalently $s$-element subsets of $\{1..a\}$.
--   2. **Segment matching event.** For labels $i,j$, window position maps $u,v$ of length $a$, and $s\in\mathbb N$, the set of codebooks $c$ for which some increasing $f,g$ satisfy
--   $$
--   c_i\bigl(u(f(t))\bigr)=c_j\bigl(v(g(t))\bigr)\quad(t\le s),
--   $$
--   i.e. the two windows have a common subsequence of length $s$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/SegmentMatchingCount.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/SegmentMatchingCount.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the BinaryEditLower mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching

namespace OAI

namespace TreeEdit.BinaryLower.RandomMatching

/-- A choice of positions for a subsequence, in their original order. -/
abbrev IncreasingPositions (a s : ℕ) := {f : Fin s → Fin a // StrictMono f}

noncomputable def increasingPositionsEquiv (a s : ℕ) :
    IncreasingPositions a s ≃ {t : Finset (Fin a) // t.card = s} := by
  classical
  refine
    { toFun := fun f => ⟨Finset.univ.image f.1, by
        rw [Finset.card_image_of_injective _ f.2.injective]
        simp⟩
      invFun := fun t => ⟨t.1.orderEmbOfFin t.2, (t.1.orderEmbOfFin t.2).strictMono⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique (by
      rw [Finset.card_image_of_injective _ f.2.injective]
      simp) (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) f.2).symm
  · intro t
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ t.1 t.2

/-- The event that two fixed windows admit a matching of size `s`. -/
noncomputable def segmentMatchingEvent {K P a : ℕ} (s : ℕ)
    (i j : Fin K) (u v : Fin a → Fin P) :
    Finset (Fin K → Fin P → Bool) := by
  classical
  exact Finset.univ.filter fun c =>
    ∃ f g : IncreasingPositions a s, ∀ t, c i (u (f.1 t)) = c j (v (g.1 t))

end TreeEdit.BinaryLower.RandomMatching

end OAI


