-- Prove2me | Definitions.hex_9e.hex_c6.Def_JwsAlgKey
-- name    : JwsAlgKey
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:32:00.396784+00:00
-- url     : https://prove2.me/theorems/9ec6fb2a-4899-599b-b4a4-f31356fc7e6a
-- title:
--   Algorithm verification: the algorithm is fixed by the key and the caller's supported list (RFC 8725 3.1)
-- statement:
--   **Algorithm fixed by the key.** An *algorithm label* and a *key identifier* are elements of two arbitrary types. A *key record* is a pair of a key identifier and one algorithm label: the algorithm the key is bound to. A *configuration* is a list of algorithm labels (the algorithms the caller supports) together with a list of key records (the verifier's own key store). A *check* is any relation $\mathrm{op}(a,k)$ between an algorithm label $a$ and a key record $k$; it stands for "the signature or MAC verifies when algorithm $a$ is performed with key record $k$", and nothing is assumed about it (it may hold for several algorithms on the same record).
--
--   **Accepts.** For a configuration $(S,K)$, a check $\mathrm{op}$, an algorithm label $a$ and a key identifier $i$, a token naming $a$ and $i$ is *accepted* when both hold: $a\in S$; and there is a record $k\in K$ with identifier $i$, bound to the algorithm $a$, such that $\mathrm{op}(a,k)$ holds. So the algorithm in the header, the algorithm the key is bound to, and the algorithm performed are the same label $a$.
--
--   **Well-formed key store.** A configuration is *well-formed* when any two records of its key list that have the same identifier are bound to the same algorithm. Acceptance does not assume this.
--
--   **Not modelled:** how a key identifier is found in a token, key material, the real algorithms, "enc" and JWE, claims and time, nested tokens, the JWK "alg" member, and any library. Sources: RFC 8725 §3.1, §2.1, §3.2; RFC 7515 §5.2.
-- source:
--   RFC 8725 (Sheffer, Hardt, Jones, Feb 2020), https://www.rfc-editor.org/rfc/rfc8725.html, section 3.1 (Perform Algorithm Verification), section 2.1 (Weak Signatures and Insufficient Signature Validation), section 3.2; RFC 7515, https://www.rfc-editor.org/rfc/rfc7515.html, section 5.2

import Mathlib

/-!
# Algorithm verification: the algorithm is fixed by the key

Sources: RFC 8725 (JSON Web Token Best Current Practices) section 3.1 ("Libraries MUST enable the
caller to specify a supported set of algorithms and MUST NOT use any other algorithms when
performing cryptographic operations. The library MUST ensure that the "alg" or "enc" header
specifies the same algorithm that is used for the cryptographic operation. Moreover, each key MUST
be used with exactly one algorithm, and this MUST be checked when the cryptographic operation is
performed."), section 2.1 (the attack: an "RS256" header changed into "HS256" so that the RSA
public key is used as the HMAC secret) and section 3.2; RFC 7515 section 5.2 ("it is an
application decision which algorithms may be used in a given context").

The verifier is reduced to what section 3.1 talks about.  `KeyRec` is a record of the verifier's
own key store: a key identifier and the one algorithm the key is bound to.  `Config` is the
verifier's configuration: the caller-specified list `supported` of algorithms and the key store
`keys`.  `op a k` is the cryptographic check ("the signature or MAC verifies"), performed with
algorithm `a` and key record `k`.  It is an abstract relation indexed by the algorithm that is
actually performed, and it may hold for several algorithms on the same key (for example an HMAC
tag computed with an RSA public key as secret).

`accepts cfg op alg kid` says that a token whose header names algorithm `alg` and key identifier
`kid` is accepted: `alg` is in the supported list, and the key store has a record with identifier
`kid` that is bound to exactly `alg`, and the check `op alg` succeeds for that record.  The
algorithm in the header, the algorithm the key is bound to, and the algorithm performed are the
same `alg` by construction.

`KeysWF cfg` says that an identifier names one algorithm: two records with the same identifier are
bound to the same algorithm.  It is a property of the key store that the verifier's author must
establish; `accepts` does not assume it.

Not modelled: how a key identifier is found in the token, key material and its sizes, the actual
algorithms, the "enc" header and JWE, claims and time, nested tokens, the JWK "alg" member, and
any library.
-/

namespace JwsAlgKey

/-- A record of the verifier's key store: an identifier and the one algorithm the key is bound to. -/
structure KeyRec (Alg KeyId : Type) where
  kid : KeyId
  alg : Alg

/-- The verifier's configuration: the caller-specified supported algorithms and the key store. -/
structure Config (Alg KeyId : Type) where
  supported : List Alg
  keys : List (KeyRec Alg KeyId)

variable {Alg KeyId : Type}

/-- A token naming algorithm `alg` and key identifier `kid` is accepted. -/
def accepts (cfg : Config Alg KeyId) (op : Alg → KeyRec Alg KeyId → Prop)
    (alg : Alg) (kid : KeyId) : Prop :=
  alg ∈ cfg.supported ∧ ∃ k ∈ cfg.keys, k.kid = kid ∧ k.alg = alg ∧ op alg k

/-- Records with the same identifier are bound to the same algorithm. -/
def KeysWF (cfg : Config Alg KeyId) : Prop :=
  ∀ k ∈ cfg.keys, ∀ k' ∈ cfg.keys, k.kid = k'.kid → k.alg = k'.alg

end JwsAlgKey


