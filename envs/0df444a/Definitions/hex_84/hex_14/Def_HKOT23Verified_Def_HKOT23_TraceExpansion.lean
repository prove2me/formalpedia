-- Prove2me | Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
-- name    : HKOT23Verified_Def_HKOT23_TraceExpansion
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:36.399261+00:00
-- url     : https://prove2.me/theorems/8414f842-fe2a-5aa5-86d3-076c7858c9f3
-- title:
--   Trace-word expansion of the tomography estimation error
-- statement:
--   The index type distinguishes d identity summands, one unknown pure-state projector, and m d² measured-column entry terms. The bundle records each fixed matrix, its scalar scale and random column factor, word coefficients, and the positions belonging to each measurement trial. These definitions express HKOT23 Eqs. (104)–(105) without assuming independence, bounded coefficients, or a design approximation; those properties require separate proofs.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Mathlib
section
set_option autoImplicit false
noncomputable section

namespace HKOT23

/-- The d identity terms, one pure-state term, and m*d^2 column-entry
terms in Appendix C's expansion before Eq. (104). -/
abbrev ErrorTerm (d m : ℕ) := Fin d ⊕ (Unit ⊕ (Fin m × Fin d × Fin d))

def errorFixedMatrix {d m : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    ErrorTerm d m → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl i => Matrix.single i i 1
  | Sum.inr (Sum.inl _) => Matrix.vecMulVec u.ofLp (star u.ofLp)
  | Sum.inr (Sum.inr z) => Matrix.single z.2.1 z.2.2 1

def errorCoefficient {d m : ℕ} (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) : ErrorTerm d m → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr z) =>
    -(((((d:ℝ)+1)/(m:ℝ)):ℝ):ℂ)*columnProjector (V z.1) (J z.1) z.2.1 z.2.2

def errorScale {d m : ℕ} : ErrorTerm d m → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => -(((((d:ℝ)+1)/(m:ℝ)):ℝ):ℂ)

def errorColumnFactor {d m : ℕ} (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) : ErrorTerm d m → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr z) => columnProjector (V z.1) (J z.1) z.2.1 z.2.2

/-- The fixed coefficient of a word in Eq. (104), independent of all
measurement unitaries and outcomes. -/
def errorWordCoefficient {d m k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (word : Fin k → ErrorTerm d m) : ℂ :=
  (∏ q, errorScale (word q))*
    Matrix.trace ((List.ofFn (fun q => errorFixedMatrix u (word q))).prod)

def errorOwner {d m : ℕ} : ErrorTerm d m → Option (Fin m)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr z) => some z.1

def errorRow {d m : ℕ} (hd : 0 < d) : ErrorTerm d m → Fin d
  | Sum.inl i => i
  | Sum.inr (Sum.inl _) => ⟨0,hd⟩
  | Sum.inr (Sum.inr z) => z.2.1

def errorCol {d m : ℕ} (hd : 0 < d) : ErrorTerm d m → Fin d
  | Sum.inl i => i
  | Sum.inr (Sum.inl _) => ⟨0,hd⟩
  | Sum.inr (Sum.inr z) => z.2.2

def wordTrialPositions {d m k : ℕ} (word : Fin k → ErrorTerm d m) (t : Fin m) :
    Finset (Fin k) := Finset.univ.filter (fun q => errorOwner (word q)=some t)

def wordTrialRows {d m k : ℕ} (hd : 0 < d) (word : Fin k → ErrorTerm d m) (t : Fin m) :
    Fin (wordTrialPositions word t).card → Fin d :=
  fun q => errorRow hd (word (((wordTrialPositions word t).equivFin).symm q).val)

def wordTrialCols {d m k : ℕ} (hd : 0 < d) (word : Fin k → ErrorTerm d m) (t : Fin m) :
    Fin (wordTrialPositions word t).card → Fin d :=
  fun q => errorCol hd (word (((wordTrialPositions word t).equivFin).symm q).val)

end HKOT23

end


