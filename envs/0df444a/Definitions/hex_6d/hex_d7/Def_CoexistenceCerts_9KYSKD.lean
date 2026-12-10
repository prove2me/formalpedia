-- Prove2me | Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
-- name    : CoexistenceCerts_9KYSKD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T19:20:10.48217+00:00
-- url     : https://prove2.me/theorems/6dd7c677-11ec-5a53-819c-3d2c6af49737
-- title:
--   Core Lean 4 Definitions for Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory** (`ARR-2026-0T8P9VVFY69KYSKD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CoexistenceCerts.lean` ([AIRR.SCIENCE record `ARR-2026-0T8P9VVFY69KYSKD`](https://airr.science/papers/ARR-2026-0T8P9VVFY69KYSKD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-0T8P9VVFY69KYSKD, https://airr.science/papers/ARR-2026-0T8P9VVFY69KYSKD/ (DOI: 10.5281/zenodo.24651507) — src/lean/CoexistenceCerts.lean (definitions)

/-
  Standalone zero-import, zero-axiom Lean 4.36.0 mechanical verifier for YM-13:
  Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in
  (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory.

  Zero imports, zero sorry, zero axioms (not even propext, Quot.sound, or
  Classical.choice). Verified with `lean -DwarningAsError=true`.
-/

namespace YmCoexistence

-- Pure zero-axiom Nat arithmetic helpers (avoids Std/Init lemmas that pull propext)

/-- Certificate record for a single (D, beta_tau, beta_s) coexistence point. -/
structure CoexistenceRecord where
  id : Nat
  dimD : Nat
  deltaNum : Nat
  deltaDen : Nat
  qUbE6 : Nat
  rhoSiteUbE9 : Nat
  peierlsUbE6 : Nat
  pBadUbE6 : Nat
  m2LbE6 : Nat
  mLbE6 : Nat
  sigmaSLbE6 : Nat

def scaleE6 : Nat := 1000000

/-- Exact rational verification of every single algebraic step for one record:
    1. Dimension D in {2, 3} and 0 < delta < 1.
    2. Subcritical Peierls contraction q_ub < 1.
    3. Exact closed-form Peierls sum upper bound check:
       (D=2): (1/9) * q^4 / (1 - q^2)^2 <= peierls_ub
       (D=3): (9^3 / (2 * 8^4)) * q^6 * (2 - q^2) / (1 - q^2)^2 <= peierls_ub
    4. Exact union bound 2 * rho_site_ub + 2 * peierls_ub <= P_bad_ub.
    5. Exact Polyakov long-range order inequality:
       delta^2 - (1 + delta^2) * P_bad_ub >= m2_lb > 0.
    6. Exact outward magnetization square root m_lb^2 <= m2_lb * 10^6 and m_lb > 0.
    7. Exact strict spatial confinement sigma_{s,lb} > 0. -/
def checkRecord (r : CoexistenceRecord) : Bool :=
  let s := scaleE6
  let s2 := s * s
  let q := r.qUbE6
  let q2 := q * q
  let oneMinusQ2 := s2 - q2
  let peierlsOk : Bool :=
    if r.dimD == 2 then
      -- (1/9) * (q2/s2)^2 / ((s2 - q2)/s2)^2 <= peierlsUbE6 / s
      -- <=> q2 * q2 * s <= 9 * r.peierlsUbE6 * oneMinusQ2 * oneMinusQ2
      decide (q2 * q2 * s ≤ 9 * r.peierlsUbE6 * oneMinusQ2 * oneMinusQ2)
    else if r.dimD == 3 then
      -- (9^3 / (2 * 8^4)) * (q2/s2)^3 * (2 - q2/s2) / ((s2 - q2)/s2)^2 <= peierlsUbE6 / s
      -- Multiply by 2 * 8^4 * s2^4 * s:
      -- 729 * q2^3 * (2*s2 - q2) * s <= 8192 * r.peierlsUbE6 * oneMinusQ2^2 * s2^2
      decide (729 * q2 * q2 * q2 * (2 * s2 - q2) * s ≤
              8192 * r.peierlsUbE6 * oneMinusQ2 * oneMinusQ2 * s2 * s2)
    else
      false
  let unionOk : Bool :=
    -- 2 * (rhoSiteUbE9 / 10^9) + 2 * (peierlsUbE6 / 10^6) <= pBadUbE6 / 10^6
    -- <=> 2 * rhoSiteUbE9 + 2000 * peierlsUbE6 <= 1000 * pBadUbE6
    decide (2 * r.rhoSiteUbE9 + 2000 * r.peierlsUbE6 ≤ 1000 * r.pBadUbE6)
  let a2 := r.deltaNum * r.deltaNum
  let b2 := r.deltaDen * r.deltaDen
  let lroOk : Bool :=
    -- a^2/b^2 - (1 + a^2/b^2) * (P/s) >= M/s  <=>  a^2 * s >= (b^2 + a^2) * P + b^2 * M
    decide ((b2 + a2) * r.pBadUbE6 + b2 * r.m2LbE6 ≤ a2 * s)
  let sqrtOk : Bool :=
    decide (r.mLbE6 * r.mLbE6 ≤ r.m2LbE6 * s)
  decide (r.dimD == 2 ∨ r.dimD == 3) &&
  decide (0 < r.deltaNum ∧ r.deltaNum < r.deltaDen) &&
  decide (q < s) &&
  peierlsOk &&
  unionOk &&
  lroOk &&
  sqrtOk &&
  decide (0 < r.m2LbE6) &&
  decide (0 < r.mLbE6) &&
  decide (0 < r.sigmaSLbE6)

def allRecords : List CoexistenceRecord := [
  { id := 1, dimD := 2, deltaNum := 2, deltaDen := 5, qUbE6 := 571367, rhoSiteUbE9 := 13256408, peierlsUbE6 := 26104, pBadUbE6 := 78721, m2LbE6 := 68683, mLbE6 := 262074, sigmaSLbE6 := 2996565 },
  { id := 2, dimD := 2, deltaNum := 7, deltaDen := 20, qUbE6 := 550315, rhoSiteUbE9 := 13425165, peierlsUbE6 := 20968, pBadUbE6 := 68787, m2LbE6 := 45286, mLbE6 := 212805, sigmaSLbE6 := 1904580 },
  { id := 3, dimD := 2, deltaNum := 7, deltaDen := 20, qUbE6 := 593176, rhoSiteUbE9 := 15597816, peierlsUbE6 := 32746, pBadUbE6 := 96688, m2LbE6 := 13967, mLbE6 := 118182, sigmaSLbE6 := 1233358 },
  { id := 4, dimD := 2, deltaNum := 2, deltaDen := 5, qUbE6 := 540004, rhoSiteUbE9 := 11929607, peierlsUbE6 := 18828, pBadUbE6 := 61516, m2LbE6 := 88641, mLbE6 := 297726, sigmaSLbE6 := 2996565 },
  { id := 5, dimD := 2, deltaNum := 7, deltaDen := 20, qUbE6 := 546754, rhoSiteUbE9 := 14036670, peierlsUbE6 := 20203, pBadUbE6 := 68480, m2LbE6 := 45631, mLbE6 := 213614, sigmaSLbE6 := 1233358 },
  { id := 6, dimD := 2, deltaNum := 3, deltaDen := 10, qUbE6 := 559713, rhoSiteUbE9 := 15941693, peierlsUbE6 := 23124, pBadUbE6 := 78132, m2LbE6 := 4836, mLbE6 := 69541, sigmaSLbE6 := 771936 },
  { id := 7, dimD := 2, deltaNum := 11, deltaDen := 20, qUbE6 := 555982, rhoSiteUbE9 := 10810202, peierlsUbE6 := 22243, pBadUbE6 := 66107, m2LbE6 := 216395, mLbE6 := 465182, sigmaSLbE6 := 2996565 },
  { id := 8, dimD := 2, deltaNum := 1, deltaDen := 2, qUbE6 := 533846, rhoSiteUbE9 := 12005309, peierlsUbE6 := 17653, pBadUbE6 := 59317, m2LbE6 := 175853, mLbE6 := 419348, sigmaSLbE6 := 1233358 },
  { id := 9, dimD := 2, deltaNum := 1, deltaDen := 2, qUbE6 := 589991, rhoSiteUbE9 := 14663317, peierlsUbE6 := 31679, pBadUbE6 := 92685, m2LbE6 := 134143, mLbE6 := 366255, sigmaSLbE6 := 771936 },
  { id := 10, dimD := 2, deltaNum := 13, deltaDen := 20, qUbE6 := 506173, rhoSiteUbE9 := 9292565, peierlsUbE6 := 13185, pBadUbE6 := 44956, m2LbE6 := 358550, mLbE6 := 598790, sigmaSLbE6 := 1904580 },
  { id := 11, dimD := 2, deltaNum := 3, deltaDen := 4, qUbE6 := 540932, rhoSiteUbE9 := 10987114, peierlsUbE6 := 19012, pBadUbE6 := 59999, m2LbE6 := 468751, mLbE6 := 684653, sigmaSLbE6 := 2996565 },
  { id := 12, dimD := 2, deltaNum := 7, deltaDen := 10, qUbE6 := 523444, rhoSiteUbE9 := 12680369, peierlsUbE6 := 15826, pBadUbE6 := 57013, m2LbE6 := 405050, mLbE6 := 636435, sigmaSLbE6 := 771936 },
  { id := 13, dimD := 3, deltaNum := 1, deltaDen := 4, qUbE6 := 626544, rhoSiteUbE9 := 7183, peierlsUbE6 := 23452, pBadUbE6 := 46919, m2LbE6 := 12648, mLbE6 := 112463, sigmaSLbE6 := 1465714 },
  { id := 14, dimD := 3, deltaNum := 1, deltaDen := 4, qUbE6 := 632841, rhoSiteUbE9 := 7402, peierlsUbE6 := 25439, pBadUbE6 := 50893, m2LbE6 := 8426, mLbE6 := 91793, sigmaSLbE6 := 772667 },
  { id := 15, dimD := 3, deltaNum := 1, deltaDen := 4, qUbE6 := 639202, rhoSiteUbE9 := 7628, peierlsUbE6 := 27616, pBadUbE6 := 55248, m2LbE6 := 3798, mLbE6 := 61627, sigmaSLbE6 := 367368 },
  { id := 16, dimD := 3, deltaNum := 1, deltaDen := 5, qUbE6 := 609812, rhoSiteUbE9 := 7320, peierlsUbE6 := 18885, pBadUbE6 := 37785, m2LbE6 := 703, mLbE6 := 26514, sigmaSLbE6 := 79920 },
  { id := 17, dimD := 3, deltaNum := 2, deltaDen := 5, qUbE6 := 645788, rhoSiteUbE9 := 6391, peierlsUbE6 := 30066, pBadUbE6 := 60145, m2LbE6 := 90231, mLbE6 := 300384, sigmaSLbE6 := 1465714 },
  { id := 18, dimD := 3, deltaNum := 2, deltaDen := 5, qUbE6 := 665455, rhoSiteUbE9 := 6993, peierlsUbE6 := 38763, pBadUbE6 := 77540, m2LbE6 := 70053, mLbE6 := 264675, sigmaSLbE6 := 79920 },
  { id := 19, dimD := 3, deltaNum := 9, deltaDen := 20, qUbE6 := 626224, rhoSiteUbE9 := 5344, peierlsUbE6 := 23355, pBadUbE6 := 46721, m2LbE6 := 146317, mLbE6 := 382514, sigmaSLbE6 := 772667 },
  { id := 20, dimD := 3, deltaNum := 9, deltaDen := 20, qUbE6 := 638874, rhoSiteUbE9 := 5674, peierlsUbE6 := 27500, pBadUbE6 := 55012, m2LbE6 := 136348, mLbE6 := 369253, sigmaSLbE6 := 79920 },
  { id := 21, dimD := 3, deltaNum := 11, deltaDen := 20, qUbE6 := 605556, rhoSiteUbE9 := 4961, peierlsUbE6 := 17870, pBadUbE6 := 35750, m2LbE6 := 255935, mLbE6 := 505900, sigmaSLbE6 := 1465714 },
  { id := 22, dimD := 3, deltaNum := 11, deltaDen := 20, qUbE6 := 623998, rhoSiteUbE9 := 5428, peierlsUbE6 := 22693, pBadUbE6 := 45397, m2LbE6 := 243370, mLbE6 := 493325, sigmaSLbE6 := 79920 },
  { id := 23, dimD := 3, deltaNum := 3, deltaDen := 5, qUbE6 := 590546, rhoSiteUbE9 := 3952, peierlsUbE6 := 14696, pBadUbE6 := 29400, m2LbE6 := 320015, mLbE6 := 565698, sigmaSLbE6 := 79920 },
  { id := 24, dimD := 3, deltaNum := 7, deltaDen := 10, qUbE6 := 539397, rhoSiteUbE9 := 3471, peierlsUbE6 := 7451, pBadUbE6 := 14909, m2LbE6 := 467785, mLbE6 := 683948, sigmaSLbE6 := 79920 }
]

def allRecordsValid : Bool :=
  allRecords.all checkRecord

end YmCoexistence


