-- Prove2me | Definitions.hex_a8.hex_ec.Def_JwsCrit
-- name    : JwsCrit
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:28:58.913708+00:00
-- url     : https://prove2.me/theorems/a8ece679-97e6-5e5c-b56a-768a630e6881
-- title:
--   JWS "crit" header parameter: recipient rejection rule and producer constraints
-- statement:
--   **The JWS "crit" header parameter.** A *header* consists of a list $N$ of strings, the Header Parameter names that are present in the JOSE Header (repetitions are possible in the model), and a list $C$ of strings, the value of the "crit" parameter. $C$ is read only when the string `crit` belongs to $N$; otherwise it is ignored.
--
--   The list `registered` is the eleven names `alg`, `jku`, `jwk`, `kid`, `x5u`, `x5c`, `x5t`, `x5t#S256`, `typ`, `cty`, `crit` (RFC 7515 §9.1.2; RFC 7518 §7.2 registers only JWE names).
--
--   **Well-formed (producer side, RFC 7515 §4 and §4.1.11).** A header is *well-formed* when (a) $N$ has no repetition, and (b) if `crit` $\in N$ then: $C$ is not empty; $C$ has no repetition; and every $c\in C$ belongs to $N$ and is not one of the eleven registered names.
--
--   **Processable (recipient side, RFC 7515 §4.1.11 and §5.2 step 5).** For a list $S$ of strings, the extension names that a recipient understands and supports, a header is *processable by $S$* when: if `crit` $\in N$ then every $c\in C$ belongs to $S$. A header without `crit` is processable by every $S$.
--
--   **Not modelled:** JSON, the values of the other parameters (the value of "crit" is taken to be an array of strings), the rule that "crit" occurs only in the protected header, the meaning of any extension, and the algorithm checks of §5.2.
-- source:
--   RFC 7515 (Jones, Bradley, Sakimura, May 2015), https://www.rfc-editor.org/rfc/rfc7515.html, section 4 (JOSE Header), section 4.1.11 ("crit"), section 5.2 step 5, section 9.1.2 (registered names), Appendix E (negative test case); RFC 7518 (Jones, May 2015), https://www.rfc-editor.org/rfc/rfc7518.html, section 7.2

import Mathlib

/-!
# The JWS "crit" (Critical) Header Parameter

Source: RFC 7515 (JSON Web Signature) section 4.1.11 ("crit"), section 4 (Header Parameters not
defined by the specification and not listed as critical MUST be ignored when not understood),
section 5.2 step 5 (the recipient must understand every field named by the "crit" value),
section 9.1.2 (the registered JWS Header Parameter names) and Appendix E (negative test case);
RFC 7518 section 7.2 (the Header Parameter names that JWA registers are all for JWE).

The JOSE Header is abstracted to the two things section 4.1.11 talks about: the list `names` of
the Header Parameter names present in it, and `critValue`, the array that is the value of the
"crit" parameter.  `critValue` is meaningful only if `"crit"` is in `names`; otherwise it is
ignored by every definition below.  A name is a string; JSON, UTF-8, the values of the other
parameters and the integrity protection of the header are not modelled.

`registered` is the set of Header Parameter names that RFC 7515 section 9.1.2 registers for JWS
(`alg`, `jku`, `jwk`, `kid`, `x5u`, `x5c`, `x5t`, `x5t#S256`, `typ`, `cty`, `crit`).  RFC 7518
registers only JWE parameters, so these are all the names "defined by this specification or JWA
for use with JWS".

`wellFormed h` collects the constraints on a producer: the parameter names are unique (section 4),
and if "crit" is present then its list is not empty, has no duplicate, and every listed name occurs
among the Header Parameter names of the header and is not a registered JWS name.  Section 4.1.11
lets a recipient reject a header that breaks these constraints; `wellFormed` does not say that a
recipient must.

`processable sup h` is the MUST of section 4.1.11 for a recipient that understands and supports
exactly the extension names in `sup`: if "crit" is present, every name in its list is in `sup`.
It says nothing about the other parameters; those are ignored when not understood.

Not modelled: JSON, the value types of the parameters (the "crit" value is taken to be an array of
strings), the requirement that "crit" occurs only in the protected header, the semantics of any
extension, and the algorithm-specific checks of section 5.2.
-/

namespace JwsCrit

/-- The Header Parameter names registered for JWS by RFC 7515 section 9.1.2. -/
def registered : List String :=
  ["alg", "jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256", "typ", "cty", "crit"]

/-- A JOSE Header reduced to the names of its parameters and the value of "crit". -/
structure Header where
  /-- The Header Parameter names present in the header. -/
  names : List String
  /-- The array that is the value of "crit"; ignored if "crit" is not in `names`. -/
  critValue : List String

/-- The producer-side constraints of RFC 7515 sections 4 and 4.1.11. -/
def wellFormed (h : Header) : Prop :=
  h.names.Nodup ∧
    ("crit" ∈ h.names →
      h.critValue ≠ [] ∧ h.critValue.Nodup ∧ ∀ n ∈ h.critValue, n ∈ h.names ∧ n ∉ registered)

instance (h : Header) : Decidable (wellFormed h) := by
  unfold wellFormed; infer_instance

/-- A recipient that understands and supports exactly the extension names `sup` can process the
header: every name listed in "crit" is one of them. -/
def processable (sup : List String) (h : Header) : Prop :=
  "crit" ∈ h.names → ∀ n ∈ h.critValue, n ∈ sup

instance (sup : List String) (h : Header) : Decidable (processable sup h) := by
  unfold processable; infer_instance

end JwsCrit


